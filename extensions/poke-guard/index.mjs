import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

const SANDBOX_HOME = process.env.HOME || process.env.USERPROFILE || os.homedir();

function resolveDataStateDir() {
  if (path.basename(SANDBOX_HOME) === 'plugin-sandbox-home') {
    return path.dirname(SANDBOX_HOME);
  }
  let cur = __dirname;
  for (let i = 0; i < 6; i += 1) {
    const candidate = path.join(cur, 'state');
    if (fs.existsSync(candidate)) return candidate;
    const parent = path.dirname(cur);
    if (parent === cur) break;
    cur = parent;
  }
  return path.resolve(__dirname, '..', '..', 'state');
}

const SOCIAL_V2_STATE_FILE = path.join(resolveDataStateDir(), 'social-v2.json');
const CURVE_CONFIG_FILE = path.join(SANDBOX_HOME, 'poke-guard-curve-config.json');
const PRESETS_FILE = path.join(SANDBOX_HOME, 'poke-guard-presets.json');
const RUNTIME_STATE_FILE = path.join(SANDBOX_HOME, 'poke-guard-state.json');
const PERSIST_DEBOUNCE_MS = 1_500;
const MAX_PERSIST_WINDOW_MS = 120 * 60 * 1000;
const MAX_POKEBACK_PERSIST_MS = 24 * 60 * 60 * 1000;
const MAX_CUSTOM_PRESETS = 20;

let persistTimer = null;
let persistSuspended = false;

const EXTENSION_META = Object.freeze({
  id: 'poke-guard',
  name: '群聊防狂戳节流',
  capsuleLabel: '防狂戳',
  version: '1.5.0',
});

export const BUILTIN_PRESETS = Object.freeze([
  Object.freeze({
    id: 'balanced',
    name: '日常均衡',
    builtin: true,
    cooldownHint: '建议冷却：个人 180s / 全群 300s',
    params: Object.freeze({
      baseProbability: 0.80,
      userDecayFactor: 0.60,
      groupDecayFactor: 0.72,
      cooldownThreshold: 0.12,
      decayWindowMin: 12,
    }),
  }),
  Object.freeze({
    id: 'anti-relay',
    name: '严防轮流戳',
    builtin: true,
    cooldownHint: '建议冷却：个人 300s / 全群 600s',
    params: Object.freeze({
      baseProbability: 0.80,
      userDecayFactor: 0.55,
      groupDecayFactor: 0.65,
      cooldownThreshold: 0.18,
      decayWindowMin: 20,
    }),
  }),
]);

const INITIAL_CUSTOM_PRESETS = Object.freeze([]);

const DEFAULT_CURVE_CONFIG = BUILTIN_PRESETS[0].params;

const FILLER_WORDS_EXACT = new Set([
  'ok', 'okay', 'kk', 'yes', 'no', 'yep', 'nope', 'lol', 'lmao', 'haha', 'hahaha',
  'test', 'testing', '测试', '收到', '好的', '好滴', '好哒', '行吧', '可以',
  '嗯嗯', '哦哦', '噢噢', '啊啊', '哈哈', '哈哈哈', '嘻嘻', '呵呵', '嘿嘿',
  '草', '艹', '卧槽', '我草', '牛', '强', '赞', '在吗', '在么', '在不在',
  '戳', '戳戳', '戳一下', '戳你', '拍', '拍拍', '拍一下', '冒泡', '路过',
]);

let curveFileCache = { mtimeMs: -1, size: -1, data: null };

const MAX_RECENT_LOGS = 40;
const MAX_GROUPS = 200;
const MAX_USERS_PER_GROUP = 500;
const USER_ANNOUNCE_COOLDOWN_MS = 10 * 60 * 1000; // 同群每 10 分钟最多触发 1 次个人冷却吐槽
const POKE_META_FRESHNESS_MS = 15_000;            // 仅信任 15 秒内的磁盘 poke 记录

// Per-group sliding window timestamps of non-owner pokes: sessionKey -> number[]
const groupPokeTimes = new Map();
// Per-user sliding window timestamps: `${sessionKey}::${actorId}` -> number[]
const userPokeTimes = new Map();
// Active cooldown deadlines: sessionKey -> tsMs, `${sessionKey}::${actorId}` -> tsMs
const groupCooldownUntil = new Map();
const userCooldownUntil = new Map();
// Rate limit personal cooldown announcements per group: sessionKey -> tsMs
const groupLastUserAnnounceAt = new Map();
// Last 0-Token first-poke pokeBack timestamp per user: `${sessionKey}::${actorId}` -> tsMs
const userLastPokeBackAt = new Map();
// Cached owner display names per group as fallback if social-v2.json hasn't flushed yet
const cachedOwnerNamesByGroup = new Map(); // sessionKey -> Set<string>
// Cached senderLower -> userId per group to prevent splitting userPokeTimes between numeric userId and fallback nickname
const cachedUserIdByGroupAndName = new Map(); // sessionKey -> Map<string, string>

function rememberGroupActorId(sessionKey, senderName, userId) {
  const nameLower = String(senderName || '').trim().toLowerCase();
  const uid = String(userId || '').trim();
  if (!sessionKey || !nameLower || !uid || nameLower === uid.toLowerCase()) return;
  let nameMap = cachedUserIdByGroupAndName.get(sessionKey);
  if (!nameMap) {
    nameMap = new Map();
    cachedUserIdByGroupAndName.set(sessionKey, nameMap);
    pruneMapCapacity(cachedUserIdByGroupAndName, MAX_GROUPS);
  }
  nameMap.set(nameLower, uid);
  pruneMapCapacity(nameMap, MAX_USERS_PER_GROUP);
}

// Lightweight mtime+size cache for social-v2.json to avoid redundant full parses on burst pokes
let diskStateCache = { mtimeMs: 0, size: -1, parsed: null };

const recentLogs = [];

const stats = {
  totalGroupPokes: 0,
  allowed: 0,
  skipped: 0,
  skippedGroupCooldown: 0,
  skippedUserCooldown: 0,
  skippedProbability: 0,
  pokeBacked: 0,
  triggeredGroupCooldown: 0,
  triggeredUserCooldown: 0,
  announcedGroupCooldown: 0,
  announcedUserCooldown: 0,
  exemptedOwner: 0,
  exemptedName: 0,
  allowedWithUnread: 0,
};

function clampNum(raw, fallback, min, max) {
  const n = Number(raw);
  if (!Number.isFinite(n)) return fallback;
  return Math.max(min, Math.min(max, n));
}

function normalizeCurveParams(raw = {}, fallback = DEFAULT_CURVE_CONFIG) {
  const baseProbability = Number(clampNum(raw?.baseProbability, fallback.baseProbability, 0.05, 1.0).toFixed(4));
  const userDecayFactor = Number(clampNum(raw?.userDecayFactor, fallback.userDecayFactor, 0.1, 0.99).toFixed(4));
  const groupDecayFactor = Number(clampNum(raw?.groupDecayFactor, fallback.groupDecayFactor, 0.1, 0.99).toFixed(4));
  const rawThreshold = clampNum(raw?.cooldownThreshold, fallback.cooldownThreshold, 0.01, 0.9);
  const cooldownThreshold = Number(Math.min(rawThreshold, Math.max(0.01, Number((baseProbability - 0.01).toFixed(4)))).toFixed(4));
  const decayWindowMin = Math.round(clampNum(raw?.decayWindowMin, fallback.decayWindowMin, 1, 120));
  return {
    baseProbability,
    userDecayFactor,
    groupDecayFactor,
    cooldownThreshold,
    decayWindowMin,
  };
}

function readCurveConfigFromDisk(filePath = CURVE_CONFIG_FILE) {
  try {
    if (!filePath || !fs.existsSync(filePath)) return null;
    const st = fs.statSync(filePath);
    if (curveFileCache.data && curveFileCache.mtimeMs === st.mtimeMs && curveFileCache.size === st.size) {
      return curveFileCache.data;
    }
    const raw = fs.readFileSync(filePath, 'utf8').replace(/^\uFEFF/, '');
    const parsed = JSON.parse(raw);
    if (!parsed || typeof parsed !== 'object' || Array.isArray(parsed)) return null;
    const normalized = normalizeCurveParams(parsed, DEFAULT_CURVE_CONFIG);
    curveFileCache = { mtimeMs: st.mtimeMs, size: st.size, data: normalized };
    return normalized;
  } catch {
    return null;
  }
}

function writeCurveConfigToDisk(raw, filePath = CURVE_CONFIG_FILE) {
  const normalized = normalizeCurveParams(raw, DEFAULT_CURVE_CONFIG);
  const dir = path.dirname(filePath);
  if (!fs.existsSync(dir)) fs.mkdirSync(dir, { recursive: true });
  const tmp = `${filePath}.${process.pid}.${Date.now()}.tmp`;
  fs.writeFileSync(tmp, JSON.stringify(normalized, null, 2), 'utf8');
  try {
    fs.renameSync(tmp, filePath);
  } catch {
    fs.copyFileSync(tmp, filePath);
    try { fs.unlinkSync(tmp); } catch {}
  }
  try {
    const st = fs.statSync(filePath);
    curveFileCache = { mtimeMs: st.mtimeMs, size: st.size, data: normalized };
  } catch {
    curveFileCache = { mtimeMs: -1, size: -1, data: normalized };
  }
  return normalized;
}

function normalizeCustomPresetEntry(raw = {}, idx = 0) {
  const name = String(raw?.name || '').trim().slice(0, 24);
  if (!name) return null;
  const rawId = String(raw?.id || '').trim().replace(/[^a-zA-Z0-9_-]/g, '').slice(0, 48);
  const id = rawId || `custom_${Date.now().toString(36)}_${idx}`;
  const params = normalizeCurveParams(raw?.params || raw, DEFAULT_CURVE_CONFIG);
  return { id, name, builtin: false, params };
}

export function writeCustomPresetsToDisk(list, filePath = PRESETS_FILE) {
  const normalized = [];
  const seenIds = new Set();
  for (let i = 0; i < (Array.isArray(list) ? list.length : 0); i += 1) {
    const item = normalizeCustomPresetEntry(list[i], i);
    if (!item || seenIds.has(item.id)) continue;
    seenIds.add(item.id);
    normalized.push(item);
    if (normalized.length >= MAX_CUSTOM_PRESETS) break;
  }
  const dir = path.dirname(filePath);
  if (!fs.existsSync(dir)) fs.mkdirSync(dir, { recursive: true });
  const tmp = `${filePath}.${process.pid}.${Date.now()}.tmp`;
  fs.writeFileSync(tmp, JSON.stringify({ version: 1, presets: normalized }, null, 2), 'utf8');
  try {
    fs.renameSync(tmp, filePath);
  } catch {
    fs.copyFileSync(tmp, filePath);
    try { fs.unlinkSync(tmp); } catch {}
  }
  return normalized;
}

export function readCustomPresetsFromDisk(filePath = PRESETS_FILE) {
  try {
    if (!filePath) return [];
    if (!fs.existsSync(filePath)) {
      return writeCustomPresetsToDisk(INITIAL_CUSTOM_PRESETS, filePath);
    }
    const raw = fs.readFileSync(filePath, 'utf8').replace(/^\uFEFF/, '');
    const parsed = JSON.parse(raw);
    const arr = Array.isArray(parsed) ? parsed : (Array.isArray(parsed?.presets) ? parsed.presets : []);
    const out = [];
    const seenIds = new Set();
    for (let i = 0; i < arr.length; i += 1) {
      const item = normalizeCustomPresetEntry(arr[i], i);
      if (!item || seenIds.has(item.id)) continue;
      seenIds.add(item.id);
      out.push(item);
      if (out.length >= MAX_CUSTOM_PRESETS) break;
    }
    return out;
  } catch {
    return [];
  }
}

export function saveCustomPreset(payload = {}, filePath = PRESETS_FILE) {
  const name = String(payload?.name || '').trim().slice(0, 24);
  if (!name) throw new Error('请输入预设名称');
  const params = normalizeCurveParams(payload?.params || payload, DEFAULT_CURVE_CONFIG);
  const current = readCustomPresetsFromDisk(filePath);
  const existingIdx = current.findIndex((p) => p.name.toLowerCase() === name.toLowerCase());
  if (existingIdx >= 0) {
    current[existingIdx] = { ...current[existingIdx], name, params };
  } else {
    if (current.length >= MAX_CUSTOM_PRESETS) {
      throw new Error(`最多保存 ${MAX_CUSTOM_PRESETS} 个自定义预设`);
    }
    const id = `custom_${Date.now().toString(36)}_${Math.random().toString(36).slice(2, 6)}`;
    current.push({ id, name, builtin: false, params });
  }
  return writeCustomPresetsToDisk(current, filePath);
}

export function deleteCustomPreset(id, filePath = PRESETS_FILE) {
  const targetId = String(id || '').trim();
  if (!targetId) throw new Error('缺少预设 ID');
  const current = readCustomPresetsFromDisk(filePath);
  const next = current.filter((p) => p.id !== targetId);
  return writeCustomPresetsToDisk(next, filePath);
}

export function isSubstantiveUnreadText(rawText) {
  let s = String(rawText || '').trim();
  if (!s) return false;
  if (/\[拍一拍\]/.test(s)) return false;
  // Strip media / sticker / CQ placeholders
  s = s.replace(/\[(?:CQ:[^\]]+|表情:[^\]]+|动画表情[^\]]*|图片[^\]]*|语音[^\]]*|视频[^\]]*|文件[^\]]*|引用[^\]]*|卡片[^\]]*|分享[^\]]*|合并转发[^\]]*|转发消息[^\]]*|红包[^\]]*|位置[^\]]*|音乐[^\]]*|未知[^\]]*)\]/gi, ' ');
  // Strip leading @mentions like "@名字 "
  s = s.replace(/@\S+/g, ' ');
  // Keep only letters, digits, CJK ideographs
  const cleaned = s.replace(/[^\p{L}\p{N}]+/gu, '').toLowerCase();
  if (cleaned.length < 2) return false;
  // Pure digits (e.g. "111", "666", "2333")
  if (/^\d+$/.test(cleaned)) return false;
  // Single repeated character (e.g. "哈哈哈哈", "嗯嗯嗯", "aaaa")
  if (/^(.)\1+$/.test(cleaned)) return false;
  // Common filler words
  if (FILLER_WORDS_EXACT.has(cleaned)) return false;
  return true;
}

function hasActorSubstantiveUnreadFromDiskOrText(sessionKey, { actorId = '', actorNameLower = '', recentUserText = '' } = {}, stateFile = SOCIAL_V2_STATE_FILE) {
  const uidStr = String(actorId || '').trim();
  const parsed = readSocialV2JsonCached(stateFile);
  const unread = parsed?.conversations?.[sessionKey]?.unread;
  if (Array.isArray(unread) && unread.length > 0) {
    for (const m of unread) {
      if (!m || m.isSelf || m.recalled || m.kind === 'poke') continue;
      const mUid = m.userId != null ? String(m.userId).trim() : '';
      const mSender = String(m.sender || '').trim().toLowerCase();
      const matched = (uidStr && uidStr !== 'unknown' && mUid && mUid === uidStr)
        || (actorNameLower && mSender && mSender === actorNameLower);
      if (!matched) continue;
      if (isSubstantiveUnreadText(m.plain || m.text || '')) return true;
    }
  }
  // Fallback: inspect recentUserText lines ("sender: content") in case social-v2.json flush lagged
  if (actorNameLower && recentUserText) {
    const lines = String(recentUserText).split(/\r?\n/).map((l) => l.trim()).filter(Boolean);
    for (const line of lines) {
      if (line.includes('[拍一拍]')) continue;
      const m = /^([^:：]{1,40})[:：]\s*(.+)$/.exec(line);
      if (!m) continue;
      const lineSender = m[1].replace(/^\[[^\]]+\]\s*/, '').trim().toLowerCase();
      if (lineSender === actorNameLower && isSubstantiveUnreadText(m[2])) {
        return true;
      }
    }
  }
  return false;
}

function normalizeConfig(config = {}, { preferExplicitCurve = false } = {}) {
  const diskCurve = preferExplicitCurve ? null : readCurveConfigFromDisk();
  const curveSource = diskCurve
    ? diskCurve
    : normalizeCurveParams(config, DEFAULT_CURVE_CONFIG);
  const userCooldownSec = clampNum(config?.userCooldownSec, 180, 0, 3600);
  const groupCooldownSec = clampNum(config?.groupCooldownSec, 300, 0, 3600);
  const allowWithUnreadMessages = config?.allowWithUnreadMessages !== false;
  const firstPokeBackEnabled = config?.firstPokeBackEnabled === true;
  const firstPokeBackCooldownMin = Math.round(clampNum(config?.firstPokeBackCooldownMin, 30, 1, 1440));
  const firstPokeBackMaxGroupPokes = Math.round(clampNum(config?.firstPokeBackMaxGroupPokes, 2, 0, 20));
  const announceGroupCooldown = config?.announceGroupCooldown === true;
  const announceUserCooldown = config?.announceUserCooldown === true;
  const exemptNames = String(config?.exemptNames || '');
  return {
    ...curveSource,
    userCooldownSec,
    groupCooldownSec,
    allowWithUnreadMessages,
    firstPokeBackEnabled,
    firstPokeBackCooldownMin,
    firstPokeBackMaxGroupPokes,
    announceGroupCooldown,
    announceUserCooldown,
    exemptNames,
  };
}

function parseExemptSet(raw) {
  const text = String(raw || '').trim();
  if (!text) return new Set();
  return new Set(
    text
      .split(/[\r\n,，;；]+/)
      .map((s) => s.trim().toLowerCase())
      .filter(Boolean)
  );
}

function isGroupSessionKey(sessionKey) {
  const key = String(sessionKey || '').trim().toLowerCase();
  return key.startsWith('group:') || key.includes(':group:');
}

function extractPokeActorFromText(recentUserText) {
  const raw = String(recentUserText || '').trim();
  if (!raw) return '';
  const lines = raw.split(/\r?\n/).map((l) => l.trim()).filter(Boolean);
  for (let i = lines.length - 1; i >= 0; i -= 1) {
    const line = lines[i];
    const idx = line.lastIndexOf('[拍一拍]');
    if (idx < 0) continue;
    const after = line.slice(idx + '[拍一拍]'.length).trim();
    const m = /^(.+?)\s+(?:拍了拍|戳了戳|拍了|戳了|拍拍|戳戳)\b/.exec(after);
    if (m && m[1]) return m[1].trim();
    const fallback = after.split(/\s+/)[0];
    if (fallback) return fallback.trim();
  }
  return '';
}

function readSocialV2JsonCached(stateFile = SOCIAL_V2_STATE_FILE) {
  try {
    if (!stateFile || !fs.existsSync(stateFile)) return null;
    const st = fs.statSync(stateFile);
    if (
      diskStateCache.parsed
      && diskStateCache.mtimeMs === st.mtimeMs
      && diskStateCache.size === st.size
    ) {
      return diskStateCache.parsed;
    }
    const raw = fs.readFileSync(stateFile, 'utf8').replace(/^\uFEFF/, '');
    const parsed = JSON.parse(raw);
    diskStateCache = { mtimeMs: st.mtimeMs, size: st.size, parsed };
    return parsed;
  } catch {
    return null;
  }
}

function readLatestPokeMetaFromDisk(sessionKey, stateFile = SOCIAL_V2_STATE_FILE) {
  const parsed = readSocialV2JsonCached(stateFile);
  const conv = parsed?.conversations?.[sessionKey];
  if (!conv || typeof conv !== 'object') return null;

  const pools = [
    ...(Array.isArray(conv.recentMessages) ? conv.recentMessages : []),
    ...(Array.isArray(conv.unread) ? conv.unread : []),
  ];
  let ownerNames = cachedOwnerNamesByGroup.get(sessionKey);
  if (!ownerNames) {
    ownerNames = new Set();
    cachedOwnerNamesByGroup.set(sessionKey, ownerNames);
    pruneMapCapacity(cachedOwnerNamesByGroup, MAX_GROUPS);
  }
  for (const m of pools) {
    if (!m) continue;
    if (m.isOwner === true && m.sender) {
      ownerNames.add(String(m.sender).trim().toLowerCase());
    }
    if (m.sender && m.userId != null) {
      rememberGroupActorId(sessionKey, m.sender, m.userId);
    }
  }

  const searchOrder = [
    ...(Array.isArray(conv.unread) ? [...conv.unread].reverse() : []),
    ...(Array.isArray(conv.recentMessages) ? [...conv.recentMessages].reverse() : []),
  ];
  for (const m of searchOrder) {
    if (m && m.kind === 'poke') {
      return {
        isOwner: m.isOwner === true,
        userId: m.userId != null ? String(m.userId).trim() : '',
        sender: m.sender ? String(m.sender).trim() : '',
        time: Number(m.time) || 0,
      };
    }
  }
  return null;
}

function pruneWindow(arr, nowMs, windowMs) {
  if (!Array.isArray(arr) || arr.length === 0) return [];
  const cutoff = nowMs - windowMs;
  let firstValid = 0;
  while (firstValid < arr.length && arr[firstValid] <= cutoff) {
    firstValid += 1;
  }
  return firstValid > 0 ? arr.slice(firstValid) : arr;
}

function pruneMapCapacity(map, maxSize) {
  if (map.size <= maxSize) return;
  const keys = [...map.keys()];
  const removeCount = map.size - Math.floor(maxSize * 0.8);
  for (let i = 0; i < removeCount && i < keys.length; i += 1) {
    map.delete(keys[i]);
  }
}

function serializeRuntimeState(nowMs = Date.now()) {
  const cutoff = nowMs - MAX_PERSIST_WINDOW_MS;
  const gPokes = {};
  for (const [k, arr] of groupPokeTimes.entries()) {
    const valid = pruneWindow(arr, nowMs, MAX_PERSIST_WINDOW_MS);
    if (valid.length > 0) gPokes[k] = valid;
  }
  const uPokes = {};
  for (const [k, arr] of userPokeTimes.entries()) {
    const valid = pruneWindow(arr, nowMs, MAX_PERSIST_WINDOW_MS);
    if (valid.length > 0) uPokes[k] = valid;
  }
  const gCd = {};
  for (const [k, until] of groupCooldownUntil.entries()) {
    if (until > nowMs) gCd[k] = until;
  }
  const uCd = {};
  for (const [k, until] of userCooldownUntil.entries()) {
    if (until > nowMs) uCd[k] = until;
  }
  const gAnn = {};
  for (const [k, ts] of groupLastUserAnnounceAt.entries()) {
    if (ts > cutoff) gAnn[k] = ts;
  }
  const pbCutoff = nowMs - MAX_POKEBACK_PERSIST_MS;
  const uPb = {};
  for (const [k, ts] of userLastPokeBackAt.entries()) {
    if (ts > pbCutoff) uPb[k] = ts;
  }
  return {
    version: 1,
    updatedAt: nowMs,
    stats: { ...stats },
    recentLogs: recentLogs.slice(0, MAX_RECENT_LOGS),
    groupPokeTimes: gPokes,
    userPokeTimes: uPokes,
    groupCooldownUntil: gCd,
    userCooldownUntil: uCd,
    groupLastUserAnnounceAt: gAnn,
    userLastPokeBackAt: uPb,
  };
}

export function flushPersistedState(filePath = RUNTIME_STATE_FILE, nowMs = Date.now()) {
  if (persistTimer) {
    clearTimeout(persistTimer);
    persistTimer = null;
  }
  try {
    const dir = path.dirname(filePath);
    if (!fs.existsSync(dir)) fs.mkdirSync(dir, { recursive: true });
    const tmp = `${filePath}.${process.pid}.${Date.now()}.tmp`;
    fs.writeFileSync(tmp, JSON.stringify(serializeRuntimeState(nowMs), null, 2), 'utf8');
    try {
      fs.renameSync(tmp, filePath);
    } catch {
      fs.copyFileSync(tmp, filePath);
      try { fs.unlinkSync(tmp); } catch {}
    }
    return true;
  } catch {
    return false;
  }
}

function schedulePersistState(filePath = RUNTIME_STATE_FILE) {
  if (persistTimer) return;
  persistTimer = setTimeout(() => {
    persistTimer = null;
    flushPersistedState(filePath);
  }, PERSIST_DEBOUNCE_MS);
  if (typeof persistTimer.unref === 'function') persistTimer.unref();
}

export function loadPersistedState(filePath = RUNTIME_STATE_FILE, nowMs = Date.now()) {
  try {
    if (!filePath || !fs.existsSync(filePath)) return false;
    const raw = fs.readFileSync(filePath, 'utf8').replace(/^\uFEFF/, '');
    const parsed = JSON.parse(raw);
    if (!parsed || typeof parsed !== 'object' || Array.isArray(parsed)) return false;

    if (parsed.stats && typeof parsed.stats === 'object') {
      for (const k of Object.keys(stats)) {
        const n = Number(parsed.stats[k]);
        if (Number.isFinite(n) && n >= 0) stats[k] = Math.floor(n);
      }
    }
    if (Array.isArray(parsed.recentLogs)) {
      recentLogs.length = 0;
      for (const item of parsed.recentLogs.slice(0, MAX_RECENT_LOGS)) {
        if (item && typeof item === 'object') recentLogs.push(item);
      }
    }
    if (parsed.groupPokeTimes && typeof parsed.groupPokeTimes === 'object') {
      for (const [k, arr] of Object.entries(parsed.groupPokeTimes)) {
        const valid = pruneWindow(Array.isArray(arr) ? arr.filter((x) => Number.isFinite(Number(x))).map(Number) : [], nowMs, MAX_PERSIST_WINDOW_MS);
        if (valid.length > 0) groupPokeTimes.set(k, valid);
      }
    }
    if (parsed.userPokeTimes && typeof parsed.userPokeTimes === 'object') {
      for (const [k, arr] of Object.entries(parsed.userPokeTimes)) {
        const valid = pruneWindow(Array.isArray(arr) ? arr.filter((x) => Number.isFinite(Number(x))).map(Number) : [], nowMs, MAX_PERSIST_WINDOW_MS);
        if (valid.length > 0) userPokeTimes.set(k, valid);
      }
    }
    if (parsed.groupCooldownUntil && typeof parsed.groupCooldownUntil === 'object') {
      for (const [k, v] of Object.entries(parsed.groupCooldownUntil)) {
        const n = Number(v);
        if (Number.isFinite(n) && n > nowMs) groupCooldownUntil.set(k, n);
      }
    }
    if (parsed.userCooldownUntil && typeof parsed.userCooldownUntil === 'object') {
      for (const [k, v] of Object.entries(parsed.userCooldownUntil)) {
        const n = Number(v);
        if (Number.isFinite(n) && n > nowMs) userCooldownUntil.set(k, n);
      }
    }
    if (parsed.groupLastUserAnnounceAt && typeof parsed.groupLastUserAnnounceAt === 'object') {
      const cutoff = nowMs - MAX_PERSIST_WINDOW_MS;
      for (const [k, v] of Object.entries(parsed.groupLastUserAnnounceAt)) {
        const n = Number(v);
        if (Number.isFinite(n) && n > cutoff) groupLastUserAnnounceAt.set(k, n);
      }
    }
    if (parsed.userLastPokeBackAt && typeof parsed.userLastPokeBackAt === 'object') {
      const pbCutoff = nowMs - MAX_POKEBACK_PERSIST_MS;
      for (const [k, v] of Object.entries(parsed.userLastPokeBackAt)) {
        const n = Number(v);
        if (Number.isFinite(n) && n > pbCutoff) userLastPokeBackAt.set(k, n);
      }
    }
    return true;
  } catch {
    return false;
  }
}

loadPersistedState();

function pushLog(entry, { persist = true } = {}) {
  recentLogs.unshift(entry);
  if (recentLogs.length > MAX_RECENT_LOGS) {
    recentLogs.length = MAX_RECENT_LOGS;
  }
  if (persist && !persistSuspended) schedulePersistState();
}

function formatTime(ts) {
  const d = new Date(ts);
  const pad = (n) => String(n).padStart(2, '0');
  return `${pad(d.getHours())}:${pad(d.getMinutes())}:${pad(d.getSeconds())}`;
}

function formatPct(p) {
  return `${Math.round(Math.max(0, Math.min(1, p)) * 100)}%`;
}

export function resetInternalState({ persist = false } = {}) {
  if (persistTimer) {
    clearTimeout(persistTimer);
    persistTimer = null;
  }
  groupPokeTimes.clear();
  userPokeTimes.clear();
  groupCooldownUntil.clear();
  userCooldownUntil.clear();
  groupLastUserAnnounceAt.clear();
  userLastPokeBackAt.clear();
  cachedOwnerNamesByGroup.clear();
  cachedUserIdByGroupAndName.clear();
  diskStateCache = { mtimeMs: 0, size: -1, parsed: null };
  recentLogs.length = 0;
  for (const k of Object.keys(stats)) stats[k] = 0;
  if (persist) flushPersistedState();
}

export function evaluatePokeWake(ctx = {}, deps = {}) {
  const prevSuspended = persistSuspended;
  if (typeof deps.now === 'function' && deps.persist !== true) {
    persistSuspended = true;
  }
  try {
    return evaluatePokeWakeInner(ctx, deps);
  } finally {
    persistSuspended = prevSuspended;
  }
}

function evaluatePokeWakeInner(ctx = {}, deps = {}) {
  const {
    sessionKey = '',
    reason = '',
    unreadCount = 0,
    isOwnerSession = false,
    recentUserText = '',
    config = {},
  } = ctx;

  if (String(reason || '').toLowerCase() !== 'poke') {
    return { skip: false };
  }
  if (isOwnerSession || !isGroupSessionKey(sessionKey)) {
    return { skip: false };
  }

  const nowMs = typeof deps.now === 'function' ? deps.now() : Date.now();
  const rand = typeof deps.random === 'function' ? deps.random() : Math.random();
  const hasExplicitCurve = Boolean(
    deps.ignoreCurveFile === true
    || (config && (
      Object.hasOwn(config, 'baseProbability')
      || Object.hasOwn(config, 'userDecayFactor')
      || Object.hasOwn(config, 'groupDecayFactor')
      || Object.hasOwn(config, 'cooldownThreshold')
      || Object.hasOwn(config, 'decayWindowMin')
    ) && deps.now)
  );
  const cfg = normalizeConfig(config, { preferExplicitCurve: hasExplicitCurve });
  const windowMs = cfg.decayWindowMin * 60 * 1000;
  const exemptSet = parseExemptSet(cfg.exemptNames);

  // Resolve actor metadata with staleness & actor-name consistency guard
  const rawDiskMeta = typeof deps.readPokeMeta === 'function'
    ? deps.readPokeMeta(sessionKey)
    : readLatestPokeMetaFromDisk(sessionKey);
  const textActor = extractPokeActorFromText(recentUserText);
  const diskFresh = Boolean(
    rawDiskMeta
    && (!rawDiskMeta.time || Math.abs(nowMs - rawDiskMeta.time) <= POKE_META_FRESHNESS_MS)
  );
  const diskMatchesText = Boolean(
    rawDiskMeta
    && (!textActor || !rawDiskMeta.sender || rawDiskMeta.sender.toLowerCase() === textActor.toLowerCase())
  );
  const diskMeta = (diskFresh && diskMatchesText) ? rawDiskMeta : null;

  const actorName = diskMeta?.sender || textActor || '';
  const actorNameLower = actorName.toLowerCase();
  if (diskMeta?.userId && actorNameLower) {
    rememberGroupActorId(sessionKey, actorNameLower, diskMeta.userId);
  }
  const cachedUid = actorNameLower
    ? (cachedUserIdByGroupAndName.get(sessionKey)?.get(actorNameLower) || '')
    : '';
  const actorId = diskMeta?.userId || cachedUid || actorNameLower || 'unknown';
  const userMapKey = `${sessionKey}::${actorId}`;

  // Merge any prior fallback-nickname bucket into canonical userId bucket so u never splits
  if (actorNameLower && actorId.toLowerCase() !== actorNameLower) {
    const aliasKey = `${sessionKey}::${actorNameLower}`;
    const aliasTimes = userPokeTimes.get(aliasKey);
    if (Array.isArray(aliasTimes) && aliasTimes.length > 0) {
      const merged = [...(userPokeTimes.get(userMapKey) || []), ...aliasTimes].sort((a, b) => a - b);
      userPokeTimes.set(userMapKey, merged);
      userPokeTimes.delete(aliasKey);
    }
    const aliasCd = userCooldownUntil.get(aliasKey) || 0;
    if (aliasCd > 0) {
      const curCd = userCooldownUntil.get(userMapKey) || 0;
      if (aliasCd > curCd) userCooldownUntil.set(userMapKey, aliasCd);
      userCooldownUntil.delete(aliasKey);
    }
    const aliasPb = userLastPokeBackAt.get(aliasKey) || 0;
    if (aliasPb > 0) {
      const curPb = userLastPokeBackAt.get(userMapKey) || 0;
      if (aliasPb > curPb) userLastPokeBackAt.set(userMapKey, aliasPb);
      userLastPokeBackAt.delete(aliasKey);
    }
  }

  stats.totalGroupPokes += 1;

  // 1. Auto-exempt owner (fresh & matching isOwner flag, fallback to cached owner name in this group)
  const cachedOwners = cachedOwnerNamesByGroup.get(sessionKey);
  const isOwnerPoke = Boolean(
    diskMeta?.isOwner === true
    || (actorNameLower && cachedOwners && cachedOwners.has(actorNameLower))
  );
  if (isOwnerPoke) {
    stats.allowed += 1;
    stats.exemptedOwner += 1;
    pushLog({ ts: nowMs, sessionKey, actor: actorName || actorId, verdict: 'allow', reason: '主人自动豁免' });
    return { skip: false };
  }

  // 2. Manual exempt nickname list
  if (actorNameLower && exemptSet.has(actorNameLower)) {
    stats.allowed += 1;
    stats.exemptedName += 1;
    pushLog({ ts: nowMs, sessionKey, actor: actorName, verdict: 'allow', reason: '豁免名单直通' });
    return { skip: false };
  }

  // 3. Active hard cooldown checks (group cooldown first, then user cooldown)
  // Cooled-down users/groups can NEVER bypass cooldown (even with other unread messages).
  const gCdUntil = groupCooldownUntil.get(sessionKey) || 0;
  if (gCdUntil > nowMs) {
    stats.skipped += 1;
    stats.skippedGroupCooldown += 1;
    const waitSec = Math.ceil((gCdUntil - nowMs) / 1000);
    pushLog({
      ts: nowMs,
      sessionKey,
      actor: actorName || actorId,
      verdict: 'skip',
      reason: `全群冷却中(剩${waitSec}s)`,
    });
    return { skip: true };
  }

  const uCdUntil = userCooldownUntil.get(userMapKey) || 0;
  if (uCdUntil > nowMs) {
    stats.skipped += 1;
    stats.skippedUserCooldown += 1;
    const waitSec = Math.ceil((uCdUntil - nowMs) / 1000);
    pushLog({
      ts: nowMs,
      sessionKey,
      actor: actorName || actorId,
      verdict: 'skip',
      reason: `个人冷却中(剩${waitSec}s)`,
    });
    return { skip: true };
  }

  // 4. Dynamic sliding window decay calculation: P(u, g) = P_base * r_user^u * r_group^g
  const gArr = pruneWindow(groupPokeTimes.get(sessionKey), nowMs, windowMs);
  const uArr = pruneWindow(userPokeTimes.get(userMapKey), nowMs, windowMs);
  const gCount = gArr.length;
  const uCount = uArr.length;

  const groupOnlyProb = cfg.baseProbability * Math.pow(cfg.groupDecayFactor, gCount);
  const effectiveProb = groupOnlyProb * Math.pow(cfg.userDecayFactor, uCount);

  // Check if the actor has substantive (non-filler) unread messages in this group.
  // Only valid when live unreadCount > 1 (otherwise the poke itself is the only unread item,
  // and any non-poke lines in social-v2.json / recentUserText are stale already-read messages).
  const hasCompanionUnread = Number(unreadCount) > 1;
  const actorHasSubstantiveUnread = hasCompanionUnread
    ? (typeof deps.hasActorSubstantiveUnread === 'function'
      ? Boolean(deps.hasActorSubstantiveUnread(sessionKey, { actorId, actorName, actorNameLower, recentUserText }))
      : hasActorSubstantiveUnreadFromDiskOrText(sessionKey, { actorId, actorNameLower, recentUserText }))
    : false;

  // Record this poke into sliding windows
  gArr.push(nowMs);
  groupPokeTimes.set(sessionKey, gArr);
  if (!actorHasSubstantiveUnread) {
    uArr.push(nowMs);
    userPokeTimes.set(userMapKey, uArr);
  }
  pruneMapCapacity(groupPokeTimes, MAX_GROUPS);
  pruneMapCapacity(userPokeTimes, MAX_GROUPS * MAX_USERS_PER_GROUP);
  const uAfter = uArr.length;
  const gAfter = gArr.length;
  const ugTransition = `u:${uCount}→${uAfter},g:${gCount}→${gAfter}`;
  const spareUNote = actorHasSubstantiveUnread ? ' · 本人未读' : '';

  // 5. Companion unread messages from the poker themselves (e.g. sent message + quick poke):
  //    allow wake ONLY when this actor has substantive unread messages (not other users' unread or stale pokes).
  //    g is recorded above, u is exempted, and cooldown thresholds still arm if breached.
  if (cfg.allowWithUnreadMessages && actorHasSubstantiveUnread) {
    let armedNote = '';
    if (cfg.groupCooldownSec > 0 && groupOnlyProb <= cfg.cooldownThreshold) {
      groupCooldownUntil.set(sessionKey, nowMs + cfg.groupCooldownSec * 1000);
      pruneMapCapacity(groupCooldownUntil, MAX_GROUPS);
      stats.triggeredGroupCooldown += 1;
      armedNote = ' · 已触发全群冷却';
    } else if (cfg.userCooldownSec > 0 && effectiveProb <= cfg.cooldownThreshold) {
      userCooldownUntil.set(userMapKey, nowMs + cfg.userCooldownSec * 1000);
      pruneMapCapacity(userCooldownUntil, MAX_GROUPS * MAX_USERS_PER_GROUP);
      stats.triggeredUserCooldown += 1;
      armedNote = ' · 已触发个人冷却';
    }
    stats.allowed += 1;
    stats.allowedWithUnread += 1;
    pushLog({
      ts: nowMs,
      sessionKey,
      actor: actorName || actorId,
      verdict: 'allow',
      reason: `本人有有效未读(${ugTransition}${armedNote})`,
    });
    return { skip: false };
  }

  // 5.5 First-poke 0-Token controlled pokeBack (opt-in toggle):
  //     When enabled, if this user has no prior poke in the decay window, has passed the personal
  //     poke-back cooldown, has no substantive unread messages, and the group is still quiet,
  //     ask Bridge to poke back directly without waking the LLM (while still counting u & g above).
  if (cfg.firstPokeBackEnabled && !actorHasSubstantiveUnread && uCount === 0) {
    const lastPb = userLastPokeBackAt.get(userMapKey) || 0;
    const pbCooldownMs = cfg.firstPokeBackCooldownMin * 60 * 1000;
    const pbReady = lastPb === 0 || (nowMs - lastPb) >= pbCooldownMs;
    const groupQuiet = gCount <= cfg.firstPokeBackMaxGroupPokes
      && !(cfg.groupCooldownSec > 0 && groupOnlyProb <= cfg.cooldownThreshold);
    if (pbReady && groupQuiet) {
      userLastPokeBackAt.set(userMapKey, nowMs);
      pruneMapCapacity(userLastPokeBackAt, MAX_GROUPS * MAX_USERS_PER_GROUP);
      stats.skipped += 1;
      stats.pokeBacked += 1;
      pushLog({
        ts: nowMs,
        sessionKey,
        actor: actorName || actorId,
        verdict: 'pokeback',
        reason: `首戳0-Token回戳(${ugTransition})`,
      });
      return { skip: true, pokeBack: true };
    }
  }

  // 6. Threshold check -> trigger group cooldown if pure group atmosphere dropped below threshold
  if (cfg.groupCooldownSec > 0 && groupOnlyProb <= cfg.cooldownThreshold) {
    groupCooldownUntil.set(sessionKey, nowMs + cfg.groupCooldownSec * 1000);
    pruneMapCapacity(groupCooldownUntil, MAX_GROUPS);
    stats.triggeredGroupCooldown += 1;

    if (cfg.announceGroupCooldown) {
      stats.allowed += 1;
      stats.announcedGroupCooldown += 1;
      pushLog({
        ts: nowMs,
        sessionKey,
        actor: actorName || actorId,
        verdict: 'announce',
        reason: `触发全群冷却(${cfg.groupCooldownSec}s · 群氛围${formatPct(groupOnlyProb)} · g:${gCount}→${gAfter})并吐槽`,
      });
      return {
        skip: false,
        extraPrompt: '【戳一戳防刷屏提示】群里大家最近连续频繁戳你，你已经有点被戳烦了。请用符合自己人设的简短一句话自然吐槽一句（表达别再戳了、接下来暂时不理戳一戳了），说完即可，不要长篇大论。',
      };
    }

    stats.skipped += 1;
    stats.skippedGroupCooldown += 1;
    pushLog({
      ts: nowMs,
      sessionKey,
      actor: actorName || actorId,
      verdict: 'skip',
      reason: `触发全群冷却(${cfg.groupCooldownSec}s · 群氛围${formatPct(groupOnlyProb)} · g:${gCount}→${gAfter})`,
    });
    return { skip: true };
  }

  // 7. Threshold check -> trigger personal cooldown if combined probability dropped below threshold
  if (cfg.userCooldownSec > 0 && effectiveProb <= cfg.cooldownThreshold) {
    userCooldownUntil.set(userMapKey, nowMs + cfg.userCooldownSec * 1000);
    pruneMapCapacity(userCooldownUntil, MAX_GROUPS * MAX_USERS_PER_GROUP);
    stats.triggeredUserCooldown += 1;

    const lastAnnounce = groupLastUserAnnounceAt.get(sessionKey) || 0;
    const canAnnounceUser = cfg.announceUserCooldown
      && (lastAnnounce === 0 || (nowMs - lastAnnounce >= USER_ANNOUNCE_COOLDOWN_MS));
    if (canAnnounceUser) {
      groupLastUserAnnounceAt.set(sessionKey, nowMs);
      pruneMapCapacity(groupLastUserAnnounceAt, MAX_GROUPS);
      stats.allowed += 1;
      stats.announcedUserCooldown += 1;
      pushLog({
        ts: nowMs,
        sessionKey,
        actor: actorName || actorId,
        verdict: 'announce',
        reason: `触发个人冷却(${cfg.userCooldownSec}s · 概率${formatPct(effectiveProb)} · ${ugTransition})并吐槽`,
      });
      const whoHint = actorName ? `「${actorName}」` : '这位群友';
      return {
        skip: false,
        extraPrompt: `【戳一戳防刷屏提示】${whoHint}最近连续频繁戳你，你有点被戳烦了。请用符合自己人设的简短一句话自然吐槽对方一句（表达别再一直戳了、接下来暂时不理他戳一戳了），说完即可，不要长篇大论。`,
      };
    }

    stats.skipped += 1;
    stats.skippedUserCooldown += 1;
    pushLog({
      ts: nowMs,
      sessionKey,
      actor: actorName || actorId,
      verdict: 'skip',
      reason: `触发个人冷却(${cfg.userCooldownSec}s · 概率${formatPct(effectiveProb)} · ${ugTransition})`,
    });
    return { skip: true };
  }

  // 8. Probability roll
  if (rand >= effectiveProb) {
    stats.skipped += 1;
    stats.skippedProbability += 1;
    pushLog({
      ts: nowMs,
      sessionKey,
      actor: actorName || actorId,
      verdict: 'skip',
      reason: `概率略过(${formatPct(effectiveProb)}${spareUNote} · ${ugTransition})`,
    });
    return { skip: true };
  }

  stats.allowed += 1;
  pushLog({
    ts: nowMs,
    sessionKey,
    actor: actorName || actorId,
    verdict: 'allow',
    reason: `放行(${formatPct(effectiveProb)}${spareUNote} · ${ugTransition})`,
  });
  return { skip: false };
}

function buildDashboardSnapshot(config = {}) {
  const nowMs = Date.now();
  const cfg = normalizeConfig(config);
  const windowMs = cfg.decayWindowMin * 60 * 1000;

  const activeGroups = [];
  for (const [sk, arr] of groupPokeTimes.entries()) {
    const valid = pruneWindow(arr, nowMs, windowMs);
    const cdUntil = groupCooldownUntil.get(sk) || 0;
    let coolingUsers = 0;
    const prefix = `${sk}::`;
    for (const [uk, until] of userCooldownUntil.entries()) {
      if (uk.startsWith(prefix) && until > nowMs) coolingUsers += 1;
    }
    if (valid.length > 0 || cdUntil > nowMs || coolingUsers > 0) {
      const groupProb = cfg.baseProbability * Math.pow(cfg.groupDecayFactor, valid.length);
      activeGroups.push({
        sessionKey: sk,
        windowPokes: valid.length,
        groupProb: Number(groupProb.toFixed(4)),
        groupCooldownRemainSec: cdUntil > nowMs ? Math.ceil((cdUntil - nowMs) / 1000) : 0,
        coolingUsers,
      });
    }
  }
  activeGroups.sort((a, b) => b.windowPokes - a.windowPokes || b.groupCooldownRemainSec - a.groupCooldownRemainSec);

  return {
    ok: true,
    nowMs,
    config: cfg,
    builtinPresets: BUILTIN_PRESETS,
    customPresets: readCustomPresetsFromDisk(),
    stats: { ...stats },
    activeGroups: activeGroups.slice(0, 12),
    recentLogs: recentLogs.slice(0, 24),
  };
}

function buildPanelHtml() {
  return `<!DOCTYPE html>
<html lang="zh-CN">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width,initial-scale=1" />
<style>
  :root {
    --surface: #f8fafd;
    --surface-2: #ffffff;
    --border: rgba(15, 23, 42, 0.08);
    --border-strong: rgba(15, 23, 42, 0.14);
    --text: #182234;
    --muted: #64748b;
    --primary: #2563eb;
    --primary-hover: #1d4ed8;
    --primary-soft: rgba(37, 99, 235, 0.10);
    --c1: #2563eb;
    --c2: #d97706;
    --c3: #059669;
    --danger: #dc2626;
    --danger-soft: rgba(220, 38, 38, 0.07);
    --ok-bg: rgba(5, 150, 105, 0.10);
    --ok-fg: #047857;
    --skip-bg: rgba(220, 38, 38, 0.10);
    --skip-fg: #b91c1c;
    --ann-bg: rgba(217, 119, 6, 0.12);
    --ann-fg: #b45309;
  }
  @media (prefers-color-scheme: dark) {
    :root {
      --surface: rgba(30, 41, 59, 0.55);
      --surface-2: rgba(15, 23, 42, 0.65);
      --border: rgba(148, 163, 184, 0.14);
      --border-strong: rgba(148, 163, 184, 0.24);
      --text: #e2e8f0;
      --muted: #94a3b8;
      --primary: #60a5fa;
      --primary-hover: #3b82f6;
      --primary-soft: rgba(96, 165, 250, 0.14);
      --c1: #60a5fa;
      --c2: #fbbf24;
      --c3: #34d399;
      --danger: #f87171;
      --danger-soft: rgba(248, 113, 113, 0.10);
      --ok-bg: rgba(52, 211, 153, 0.14);
      --ok-fg: #6ee7b7;
      --skip-bg: rgba(248, 113, 113, 0.14);
      --skip-fg: #fca5a5;
      --ann-bg: rgba(251, 191, 36, 0.14);
      --ann-fg: #fcd34d;
    }
  }
  * { box-sizing: border-box; }
  html, body {
    margin: 0;
    padding: 0;
    background: transparent;
    color: var(--text);
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", "PingFang SC", "Microsoft YaHei", sans-serif;
    font-size: 13px;
    line-height: 1.45;
  }
  #panelRoot {
    width: 100%;
    padding: 2px 2px 4px;
    display: flex;
    flex-direction: column;
    gap: 10px;
  }

  .toolbar {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    flex-wrap: wrap;
    padding: 2px 2px 0;
  }
  .status-line {
    display: flex;
    align-items: center;
    gap: 8px;
    flex-wrap: wrap;
    font-size: 12px;
    color: var(--muted);
  }
  .live-dot {
    width: 7px;
    height: 7px;
    border-radius: 50%;
    background: var(--c3);
    box-shadow: 0 0 0 3px rgba(5, 150, 105, 0.16);
    flex-shrink: 0;
  }
  .toolbar-actions { display: flex; gap: 6px; align-items: center; }

  .btn {
    border: 1px solid var(--border-strong);
    background: var(--surface-2);
    color: var(--text);
    border-radius: 8px;
    padding: 5px 11px;
    font-size: 12px;
    font-weight: 500;
    cursor: pointer;
    transition: background .15s, border-color .15s, opacity .15s;
  }
  .btn:hover:not(:disabled) { border-color: var(--primary); color: var(--primary); }
  .btn:disabled { opacity: 0.45; cursor: not-allowed; }
  .btn-primary {
    background: var(--primary);
    border-color: var(--primary);
    color: #fff;
  }
  .btn-primary:hover:not(:disabled) { background: var(--primary-hover); border-color: var(--primary-hover); color: #fff; }
  .btn-ghost {
    border-color: transparent;
    background: transparent;
    color: var(--muted);
    padding: 5px 8px;
  }
  .btn-ghost:hover:not(:disabled) { color: var(--text); background: var(--surface); border-color: transparent; }

  .kpis {
    display: grid;
    grid-template-columns: repeat(4, minmax(0, 1fr));
    gap: 8px;
  }
  .kpi {
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: 10px;
    padding: 9px 12px;
  }
  .kpi-k { font-size: 11px; color: var(--muted); }
  .kpi-v { font-size: 20px; font-weight: 700; margin-top: 2px; letter-spacing: -0.02em; font-variant-numeric: tabular-nums; }
  .kpi-s { font-size: 11px; color: var(--muted); margin-top: 2px; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }

  .section {
    background: var(--surface);
    border: 1px solid var(--border);
    border-radius: 12px;
    padding: 12px 14px;
  }
  .sec-head {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
    flex-wrap: wrap;
    margin-bottom: 10px;
  }
  .sec-title { font-size: 13px; font-weight: 600; color: var(--text); }

  .legend {
    display: flex;
    gap: 12px;
    flex-wrap: wrap;
    font-size: 11.5px;
    color: var(--muted);
  }
  .lg { display: inline-flex; align-items: center; gap: 5px; }
  .lg-line { width: 12px; height: 2.5px; border-radius: 2px; display: inline-block; }
  .lg-dash { width: 12px; height: 0; border-top: 2px dashed var(--danger); display: inline-block; }

  .chart-shell {
    position: relative;
    background: var(--surface-2);
    border: 1px solid var(--border);
    border-radius: 10px;
    padding: 8px 10px 4px;
  }
  .chart-svg { width: 100%; height: 225px; display: block; overflow: visible; }
  .chart-tip {
    position: absolute;
    top: 10px;
    right: 12px;
    background: var(--surface-2);
    border: 1px solid var(--border-strong);
    border-radius: 8px;
    padding: 5px 9px;
    font-size: 11.5px;
    color: var(--text);
    box-shadow: 0 4px 12px rgba(15, 23, 42, 0.08);
    pointer-events: none;
    display: none;
    gap: 10px;
    align-items: center;
    font-variant-numeric: tabular-nums;
  }
  .chart-tip.show { display: flex; }

  .milestones {
    display: grid;
    grid-template-columns: repeat(3, minmax(0, 1fr));
    gap: 8px;
    margin-top: 10px;
  }
  .ms {
    background: var(--surface-2);
    border: 1px solid var(--border);
    border-radius: 9px;
    padding: 7px 10px;
    display: flex;
    flex-direction: column;
    gap: 2px;
  }
  .ms-k { font-size: 11px; color: var(--muted); }
  .ms-v { font-size: 12.5px; font-weight: 600; color: var(--text); font-variant-numeric: tabular-nums; }

  .controls {
    display: grid;
    grid-template-columns: repeat(5, minmax(0, 1fr));
    gap: 8px;
    margin-top: 10px;
  }
  .ctrl {
    background: var(--surface-2);
    border: 1px solid var(--border);
    border-radius: 9px;
    padding: 8px 9px;
    display: flex;
    flex-direction: column;
    gap: 6px;
  }
  .ctrl-top {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 4px;
  }
  .ctrl-label { font-size: 11.5px; color: var(--muted); white-space: nowrap; }
  .num-wrap {
    display: inline-flex;
    align-items: center;
    gap: 2px;
    background: var(--surface);
    border: 1px solid var(--border-strong);
    border-radius: 6px;
    padding: 1px 5px;
  }
  .num-wrap:focus-within { border-color: var(--primary); }
  .num-input {
    width: 44px;
    border: 0;
    outline: none;
    background: transparent;
    color: var(--primary);
    font-size: 12px;
    font-weight: 600;
    text-align: right;
    font-variant-numeric: tabular-nums;
    padding: 1px 0;
  }
  .num-unit { font-size: 11px; color: var(--muted); user-select: none; }
  input[type="range"] {
    width: 100%;
    height: 4px;
    accent-color: var(--primary);
    cursor: pointer;
    margin: 2px 0 0;
  }

  .save-bar {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
    flex-wrap: wrap;
    margin-top: 10px;
    padding-top: 10px;
    border-top: 1px solid var(--border);
  }
  .save-status { font-size: 12px; color: var(--muted); display: flex; align-items: center; gap: 6px; }
  .save-status.dirty { color: var(--c2); font-weight: 500; }
  .save-status.saved { color: var(--c3); font-weight: 500; }
  .save-status.error { color: var(--danger); font-weight: 500; }
  .save-btns { display: flex; gap: 6px; align-items: center; }

  .preset-bar {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
    flex-wrap: wrap;
    margin-top: 10px;
    padding: 8px 10px;
    border-radius: 9px;
    background: var(--surface-2);
    border: 1px solid var(--border);
  }
  .preset-chips {
    display: flex;
    align-items: center;
    gap: 6px;
    flex-wrap: wrap;
    flex: 1;
    min-width: 0;
  }
  .preset-label {
    font-size: 11.5px;
    color: var(--muted);
    font-weight: 600;
    margin-right: 2px;
    white-space: nowrap;
  }
  .preset-chip {
    display: inline-flex;
    align-items: center;
    gap: 4px;
    border: 1px solid var(--border-strong);
    background: var(--surface);
    color: var(--text);
    border-radius: 999px;
    padding: 3px 9px;
    font-size: 11.5px;
    cursor: pointer;
    transition: all .15s ease;
    max-width: 190px;
  }
  .preset-chip:hover { border-color: var(--primary); color: var(--primary); }
  .preset-chip.active {
    background: var(--primary-soft);
    border-color: var(--primary);
    color: var(--primary);
    font-weight: 600;
  }
  .preset-chip-name {
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
  }
  .preset-chip-del {
    border: 0;
    background: transparent;
    color: var(--muted);
    cursor: pointer;
    font-size: 12px;
    line-height: 1;
    padding: 0 2px;
    border-radius: 50%;
  }
  .preset-chip-del:hover { color: var(--danger); background: var(--danger-soft); }
  .preset-add-wrap {
    display: inline-flex;
    align-items: center;
    gap: 5px;
  }
  .preset-input {
    width: 128px;
    border: 1px solid var(--border-strong);
    border-radius: 7px;
    background: var(--surface);
    color: var(--text);
    font-size: 12px;
    padding: 4px 8px;
    outline: none;
  }
  .preset-input:focus { border-color: var(--primary); }
  .preset-hint {
    width: 100%;
    font-size: 11px;
    color: var(--muted);
    margin-top: 2px;
  }

  .monitor-grid {
    display: grid;
    grid-template-columns: minmax(0, 1fr) minmax(0, 1.35fr);
    gap: 10px;
  }
  .group-list, .log-list {
    display: flex;
    flex-direction: column;
    gap: 6px;
    max-height: 195px;
    overflow-y: auto;
  }
  .g-row {
    display: flex;
    align-items: center;
    gap: 8px;
    padding: 6px 9px;
    border-radius: 8px;
    background: var(--surface-2);
    border: 1px solid var(--border);
  }
  .g-key { font-family: ui-monospace, SFMono-Regular, Consolas, monospace; font-size: 11.5px; color: var(--muted); min-width: 110px; }
  .bar-wrap { flex: 1; height: 6px; background: rgba(148, 163, 184, 0.20); border-radius: 999px; overflow: hidden; }
  .bar-fill { height: 100%; border-radius: 999px; transition: width .25s ease; }
  .g-meta { font-size: 11.5px; color: var(--muted); white-space: nowrap; font-variant-numeric: tabular-nums; }

  .log-item {
    display: flex;
    align-items: center;
    gap: 7px;
    padding: 6px 9px;
    border-radius: 8px;
    background: var(--surface-2);
    border: 1px solid var(--border);
    font-size: 12px;
    flex-wrap: wrap;
  }
  .badge { padding: 1px 6px; border-radius: 5px; font-size: 11px; font-weight: 600; }
  .badge.allow { background: var(--ok-bg); color: var(--ok-fg); }
  .badge.skip { background: var(--skip-bg); color: var(--skip-fg); }
  .badge.announce { background: var(--ann-bg); color: var(--ann-fg); }
  .badge.pokeback { background: var(--primary-soft); color: var(--primary); }
  .mono { font-family: ui-monospace, SFMono-Regular, Consolas, monospace; color: var(--muted); font-size: 11.5px; }
  .empty { text-align: center; color: var(--muted); padding: 16px 8px; font-size: 12px; }

  @media (max-width: 900px) {
    .controls { grid-template-columns: repeat(2, minmax(0, 1fr)); }
    .monitor-grid { grid-template-columns: 1fr; }
  }
  @media (max-width: 640px) {
    .kpis { grid-template-columns: repeat(2, minmax(0, 1fr)); }
    .milestones { grid-template-columns: 1fr; }
  }
</style>
</head>
<body>
<div id="panelRoot">
  <div class="toolbar">
    <div class="status-line">
      <span class="live-dot"></span>
      <span id="syncPill">加载中...</span>
      <span>·</span>
      <span id="cfgNote">读取生效参数...</span>
    </div>
    <div class="toolbar-actions">
      <button class="btn" id="btnRefresh" type="button">刷新数据</button>
      <button class="btn" id="btnClear" type="button">清空统计</button>
    </div>
  </div>

  <div class="kpis">
    <div class="kpi"><div class="kpi-k">累计群戳</div><div class="kpi-v" id="kTotal">0</div><div class="kpi-s" id="kAllow">放行 0 次</div></div>
    <div class="kpi"><div class="kpi-k">已拦截省下</div><div class="kpi-v" id="kSkip">0</div><div class="kpi-s" id="kRate">拦截率 0%</div></div>
    <div class="kpi"><div class="kpi-k">冷却触发</div><div class="kpi-v" id="kCd">0</div><div class="kpi-s" id="kCdSub">个人 0 · 全群 0</div></div>
    <div class="kpi"><div class="kpi-k">直通豁免</div><div class="kpi-v" id="kEx">0</div><div class="kpi-s" id="kExSub">主人 0 · 未读 0</div></div>
  </div>

  <div class="section">
    <div class="sec-head">
      <span class="sec-title">双因子衰减曲线与参数调节</span>
      <div class="legend">
        <span class="lg"><i class="lg-line" style="background:var(--c1)"></i>单人狂戳</span>
        <span class="lg"><i class="lg-line" style="background:var(--c2)"></i>跟风戳（前人已冷却）</span>
        <span class="lg"><i class="lg-line" style="background:var(--c3)"></i>全群氛围（不同人）</span>
        <span class="lg"><i class="lg-dash"></i>冷却阈值</span>
      </div>
    </div>

    <div class="chart-shell">
      <div id="chartTip" class="chart-tip"></div>
      <div id="chartWrap"></div>
    </div>

    <div class="milestones" id="milestones"></div>

    <div class="controls">
      <div class="ctrl">
        <div class="ctrl-top">
          <span class="ctrl-label">初始概率</span>
          <span class="num-wrap"><input class="num-input" id="nBase" type="number" min="5" max="100" step="1" value="100" /><span class="num-unit">%</span></span>
        </div>
        <input id="sBase" type="range" min="5" max="100" step="1" value="100" />
      </div>
      <div class="ctrl">
        <div class="ctrl-top">
          <span class="ctrl-label">个人衰减</span>
          <span class="num-wrap"><input class="num-input" id="nUser" type="number" min="0.10" max="0.99" step="0.01" value="0.60" /><span class="num-unit">×</span></span>
        </div>
        <input id="sUser" type="range" min="0.10" max="0.99" step="0.01" value="0.60" />
      </div>
      <div class="ctrl">
        <div class="ctrl-top">
          <span class="ctrl-label">群衰减</span>
          <span class="num-wrap"><input class="num-input" id="nGroup" type="number" min="0.10" max="0.99" step="0.01" value="0.80" /><span class="num-unit">×</span></span>
        </div>
        <input id="sGroup" type="range" min="0.10" max="0.99" step="0.01" value="0.80" />
      </div>
      <div class="ctrl">
        <div class="ctrl-top">
          <span class="ctrl-label">冷却阈值</span>
          <span class="num-wrap"><input class="num-input" id="nThresh" type="number" min="1" max="90" step="1" value="12" /><span class="num-unit">%</span></span>
        </div>
        <input id="sThresh" type="range" min="1" max="90" step="1" value="12" />
      </div>
      <div class="ctrl">
        <div class="ctrl-top">
          <span class="ctrl-label">滑动窗口</span>
          <span class="num-wrap"><input class="num-input" id="nWin" type="number" min="1" max="120" step="1" value="8" /><span class="num-unit">分</span></span>
        </div>
        <input id="sWin" type="range" min="1" max="120" step="1" value="8" />
      </div>
    </div>

    <div class="preset-bar">
      <div class="preset-chips" id="presetChips">
        <span class="preset-label">方案预设</span>
      </div>
      <div class="preset-add-wrap">
        <button class="btn btn-ghost" id="btnAddPresetToggle" type="button">+ 存为预设</button>
        <input class="preset-input" id="presetNameInput" type="text" maxlength="24" placeholder="输入预设名称..." hidden />
        <button class="btn btn-primary" id="btnConfirmAddPreset" type="button" hidden>保存预设</button>
        <button class="btn" id="btnCancelAddPreset" type="button" hidden>取消</button>
      </div>
      <div class="preset-hint" id="presetCooldownHint" hidden></div>
    </div>

    <div class="save-bar">
      <span id="saveStatus" class="save-status">拖动滑块、输入数字或点击上方预设预览曲线，点击右侧保存后生效</span>
      <div class="save-btns">
        <button class="btn btn-ghost" id="btnDefaults" type="button">恢复默认</button>
        <button class="btn" id="btnReset" type="button" disabled>重置</button>
        <button class="btn btn-primary" id="btnSave" type="button" disabled>保存参数</button>
      </div>
    </div>
  </div>

  <div class="monitor-grid">
    <div class="section">
      <div class="sec-head">
        <span class="sec-title">活跃群氛围</span>
      </div>
      <div id="groupList" class="group-list"><div class="empty">当前没有活跃群戳记录</div></div>
    </div>
    <div class="section">
      <div class="sec-head">
        <span class="sec-title">最近判定记录</span>
      </div>
      <div id="logList" class="log-list"><div class="empty">暂无群戳判定记录</div></div>
    </div>
  </div>
</div>

<script>
  const DEFAULT_CURVE = { baseProbability: 0.80, userDecayFactor: 0.60, groupDecayFactor: 0.72, cooldownThreshold: 0.12, decayWindowMin: 12 };
  let builtinPresets = [
    { id: 'balanced', name: '日常均衡', builtin: true, cooldownHint: '建议冷却：个人 180s / 全群 300s', params: { ...DEFAULT_CURVE } },
    { id: 'anti-relay', name: '严防轮流戳', builtin: true, cooldownHint: '建议冷却：个人 300s / 全群 600s', params: { baseProbability: 0.80, userDecayFactor: 0.55, groupDecayFactor: 0.65, cooldownThreshold: 0.18, decayWindowMin: 20 } },
  ];
  let customPresets = [];
  let seq = 0;
  const pending = new Map();
  let savedCurve = { ...DEFAULT_CURVE };
  let dirty = false;
  let lastReportedHeight = 0;

  function callExtAction(action, payload = {}) {
    return new Promise((resolve, reject) => {
      const reqId = 'pg_' + (++seq) + '_' + Date.now();
      const timer = setTimeout(() => {
        pending.delete(reqId);
        reject(new Error('action timeout'));
      }, 10000);
      pending.set(reqId, { resolve, reject, timer });
      window.parent.postMessage({ type: 'hakimi-ext-action', reqId, action, payload }, '*');
    });
  }

  window.addEventListener('message', (ev) => {
    const msg = ev && ev.data;
    if (!msg || msg.type !== 'hakimi-ext-result' || !msg.reqId) return;
    const item = pending.get(msg.reqId);
    if (!item) return;
    clearTimeout(item.timer);
    pending.delete(msg.reqId);
    if (msg.ok) item.resolve(msg.result);
    else item.reject(new Error(msg.error || 'action failed'));
  });

  function postResize() {
    const root = document.getElementById('panelRoot');
    if (!root) return;
    const rectH = Math.ceil(root.getBoundingClientRect().height) + 8;
    const clamped = Math.max(320, Math.min(1200, rectH));
    if (Math.abs(clamped - lastReportedHeight) >= 2) {
      lastReportedHeight = clamped;
      window.parent.postMessage({ type: 'hakimi-ext-resize', height: clamped }, '*');
    }
  }

  if (typeof ResizeObserver !== 'undefined') {
    const ro = new ResizeObserver(() => postResize());
    ro.observe(document.getElementById('panelRoot'));
  }

  function esc(s) {
    return String(s ?? '').replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  }
  function pct(v) { return Math.round(Math.max(0, Math.min(1, v)) * 100) + '%'; }
  function clamp(v, min, max) { return Math.max(min, Math.min(max, v)); }
  function fmtTime(ts) {
    const d = new Date(ts);
    const p = (n) => String(n).padStart(2, '0');
    return p(d.getHours()) + ':' + p(d.getMinutes()) + ':' + p(d.getSeconds());
  }

  const fields = [
    { key: 'baseProbability', s: document.getElementById('sBase'), n: document.getElementById('nBase'), min: 5, max: 100, step: 1, scale: 100, decimals: 0 },
    { key: 'userDecayFactor', s: document.getElementById('sUser'), n: document.getElementById('nUser'), min: 0.10, max: 0.99, step: 0.01, scale: 1, decimals: 2 },
    { key: 'groupDecayFactor', s: document.getElementById('sGroup'), n: document.getElementById('nGroup'), min: 0.10, max: 0.99, step: 0.01, scale: 1, decimals: 2 },
    { key: 'cooldownThreshold', s: document.getElementById('sThresh'), n: document.getElementById('nThresh'), min: 1, max: 90, step: 1, scale: 100, decimals: 0 },
    { key: 'decayWindowMin', s: document.getElementById('sWin'), n: document.getElementById('nWin'), min: 1, max: 120, step: 1, scale: 1, decimals: 0 },
  ];

  function readDraftCurve() {
    const out = {};
    for (const f of fields) {
      const raw = Number(f.s.value);
      const val = Number.isFinite(raw) ? clamp(raw, f.min, f.max) : f.min;
      out[f.key] = f.scale === 100 ? Number((val / 100).toFixed(4)) : Number(val.toFixed(4));
    }
    if (out.cooldownThreshold >= out.baseProbability) {
      out.cooldownThreshold = Math.max(0.01, Number((out.baseProbability - 0.01).toFixed(4)));
    }
    return out;
  }

  function sameCurve(a, b) {
    return (
      Math.abs((a.baseProbability || 0) - (b.baseProbability || 0)) < 0.001
      && Math.abs((a.userDecayFactor || 0) - (b.userDecayFactor || 0)) < 0.001
      && Math.abs((a.groupDecayFactor || 0) - (b.groupDecayFactor || 0)) < 0.001
      && Math.abs((a.cooldownThreshold || 0) - (b.cooldownThreshold || 0)) < 0.001
      && Math.round(a.decayWindowMin || 8) === Math.round(b.decayWindowMin || 8)
    );
  }

  function updateDirtyUI(statusText, statusClass) {
    const draft = readDraftCurve();
    dirty = !sameCurve(draft, savedCurve);
    document.getElementById('btnSave').disabled = !dirty;
    document.getElementById('btnReset').disabled = !dirty;
    const st = document.getElementById('saveStatus');
    if (statusText) {
      st.textContent = statusText;
      st.className = 'save-status ' + (statusClass || '');
    } else if (dirty) {
      st.textContent = '● 参数已修改（仅预览），点击「保存参数」生效';
      st.className = 'save-status dirty';
    } else {
      st.textContent = '当前参数已生效 · 可拖动滑块或直接输入数字调整';
      st.className = 'save-status';
    }
  }

  function applyCurveToControls(cfg) {
    for (const f of fields) {
      const raw = Number(cfg[f.key] ?? DEFAULT_CURVE[f.key]);
      const displayVal = clamp(raw * f.scale, f.min, f.max);
      const formatted = f.decimals > 0 ? displayVal.toFixed(f.decimals) : String(Math.round(displayVal));
      f.s.value = formatted;
      f.n.value = formatted;
    }
    renderChart();
    updateDirtyUI();
  }

  let chartSeries = null;
  function renderChart() {
    const c = readDraftCurve();
    const pBase = c.baseProbability;
    const rUser = c.userDecayFactor;
    const rGroup = c.groupDecayFactor;
    const thresh = c.cooldownThreshold;
    const winMin = c.decayWindowMin;

    const maxSteps = 12;
    const solo = [];
    let soloCdAt = null;
    for (let k = 1; k <= maxSteps; k++) {
      const y = pBase * Math.pow(rUser, k - 1) * Math.pow(rGroup, k - 1);
      if (soloCdAt === null && y <= thresh) soloCdAt = k;
      solo.push({ x: k, y: (soloCdAt !== null && k > soloCdAt) ? 0 : y });
    }

    const gPre = soloCdAt ? soloCdAt : 3;
    const follower = [];
    let folCdAt = null;
    for (let k = 1; k <= 6; k++) {
      const y = pBase * Math.pow(rUser, k - 1) * Math.pow(rGroup, gPre + k - 1);
      if (folCdAt === null && y <= thresh) folCdAt = k;
      follower.push({ x: k, y: (folCdAt !== null && k > folCdAt) ? 0 : y });
    }

    const group = [];
    let grpCdAt = null;
    for (let k = 1; k <= maxSteps; k++) {
      const y = pBase * Math.pow(rGroup, k - 1);
      if (grpCdAt === null && y <= thresh) grpCdAt = k;
      group.push({ x: k, y: (grpCdAt !== null && k > grpCdAt) ? 0 : y });
    }
    chartSeries = { solo, follower, group, maxSteps, thresh };

    const W = 760, H = 225, padL = 42, padR = 16, padT = 16, padB = 28;
    const pw = W - padL - padR, ph = H - padT - padB;
    const sx = (k) => padL + ((k - 1) / (maxSteps - 1)) * pw;
    const sy = (p) => padT + (1 - Math.max(0, Math.min(1, p))) * ph;
    const linePath = (pts) => pts.map((pt, i) => (i ? 'L' : 'M') + sx(pt.x).toFixed(1) + ' ' + sy(pt.y).toFixed(1)).join(' ');
    const areaPath = (pts) => {
      if (!pts.length) return '';
      return linePath(pts) + ' L' + sx(pts[pts.length - 1].x).toFixed(1) + ' ' + sy(0).toFixed(1) + ' L' + sx(pts[0].x).toFixed(1) + ' ' + sy(0).toFixed(1) + ' Z';
    };

    const yTicks = [0, 0.25, 0.5, 0.75, 1];
    const gridHtml = yTicks.map((t) => {
      const y = sy(t).toFixed(1);
      return '<line x1="' + padL + '" y1="' + y + '" x2="' + (W - padR) + '" y2="' + y + '" stroke="var(--border)" stroke-dasharray="' + (t === 0 ? '' : '3 4') + '"/>' +
        '<text x="' + (padL - 8) + '" y="' + (Number(y) + 4) + '" text-anchor="end" fill="var(--muted)" font-size="10.5">' + Math.round(t * 100) + '%</text>';
    }).join('');

    const xTicks = Array.from({ length: maxSteps }, (_, i) => i + 1).map((k) =>
      '<text x="' + sx(k).toFixed(1) + '" y="' + (H - 8) + '" text-anchor="middle" fill="var(--muted)" font-size="10.5">' + k + '</text>'
    ).join('');

    const ty = sy(thresh).toFixed(1);
    const cdZoneH = Math.max(0, sy(0) - Number(ty)).toFixed(1);

    const drawDots = (pts, color, highlightPred) => pts.map((pt) => {
      const hi = highlightPred(pt);
      const r = hi ? 4.4 : 2.6;
      const stroke = hi ? ' stroke="var(--surface-2)" stroke-width="1.8"' : '';
      return '<circle cx="' + sx(pt.x).toFixed(1) + '" cy="' + sy(pt.y).toFixed(1) + '" r="' + r + '" fill="' + color + '"' + stroke + '/>';
    }).join('');

    const hitCols = Array.from({ length: maxSteps }, (_, i) => {
      const k = i + 1;
      const cx = sx(k);
      const colW = pw / (maxSteps - 1);
      return '<rect class="hit-col" data-k="' + k + '" x="' + (cx - colW / 2).toFixed(1) + '" y="' + padT + '" width="' + colW.toFixed(1) + '" height="' + ph + '" fill="transparent" style="cursor:crosshair"/>';
    }).join('');

    document.getElementById('chartWrap').innerHTML =
      '<svg class="chart-svg" viewBox="0 0 ' + W + ' ' + H + '" preserveAspectRatio="xMidYMid meet">' +
        '<defs>' +
          '<linearGradient id="gSolo" x1="0" y1="0" x2="0" y2="1"><stop offset="0%" stop-color="var(--c1)" stop-opacity="0.14"/><stop offset="100%" stop-color="var(--c1)" stop-opacity="0"/></linearGradient>' +
        '</defs>' +
        '<rect x="' + padL + '" y="' + ty + '" width="' + pw + '" height="' + cdZoneH + '" fill="var(--danger-soft)" rx="2"/>' +
        gridHtml + xTicks +
        '<line x1="' + padL + '" y1="' + ty + '" x2="' + (W - padR) + '" y2="' + ty + '" stroke="var(--danger)" stroke-width="1.4" stroke-dasharray="5 4"/>' +
        '<text x="' + (W - padR - 4) + '" y="' + (Number(ty) - 5) + '" text-anchor="end" fill="var(--danger)" font-size="10.5" font-weight="600">冷却线 ' + pct(thresh) + '</text>' +
        '<path d="' + areaPath(solo) + '" fill="url(#gSolo)"/>' +
        '<path d="' + linePath(group) + '" fill="none" stroke="var(--c3)" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round"/>' +
        '<path d="' + linePath(follower) + '" fill="none" stroke="var(--c2)" stroke-width="2.1" stroke-linecap="round" stroke-linejoin="round"/>' +
        '<path d="' + linePath(solo) + '" fill="none" stroke="var(--c1)" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round"/>' +
        drawDots(group, 'var(--c3)', (pt) => pt.x === grpCdAt) +
        drawDots(follower, 'var(--c2)', (pt) => pt.x === 1 || pt.x === folCdAt) +
        drawDots(solo, 'var(--c1)', (pt) => pt.x === soloCdAt) +
        '<line id="hoverGuide" x1="0" y1="' + padT + '" x2="0" y2="' + (padT + ph) + '" stroke="var(--border-strong)" stroke-dasharray="3 3" visibility="hidden"/>' +
        hitCols +
      '</svg>';

    const tip = document.getElementById('chartTip');
    const guide = document.getElementById('hoverGuide');
    document.querySelectorAll('.hit-col').forEach((el) => {
      el.addEventListener('mouseenter', () => {
        const k = Number(el.getAttribute('data-k'));
        const sPt = solo[k - 1];
        const gPt = group[k - 1];
        const fPt = follower[k - 1];
        if (guide) {
          guide.setAttribute('x1', sx(k).toFixed(1));
          guide.setAttribute('x2', sx(k).toFixed(1));
          guide.setAttribute('visibility', 'visible');
        }
        tip.innerHTML =
          '<strong>第 ' + k + ' 戳</strong>' +
          '<span style="color:var(--c1)">单人 ' + pct(sPt ? sPt.y : 0) + '</span>' +
          (fPt ? ('<span style="color:var(--c2)">跟风 ' + pct(fPt.y) + '</span>') : '') +
          '<span style="color:var(--c3)">群氛围 ' + pct(gPt ? gPt.y : 0) + '</span>';
        tip.classList.add('show');
      });
    });
    document.getElementById('chartWrap').onmouseleave = () => {
      tip.classList.remove('show');
      if (guide) guide.setAttribute('visibility', 'hidden');
    };

    document.getElementById('milestones').innerHTML =
      '<div class="ms"><span class="ms-k">单人狂戳</span><span class="ms-v">' + (soloCdAt ? ('第 ' + soloCdAt + ' 戳进个人冷却') : (maxSteps + ' 戳内未进冷却')) + '</span></div>' +
      '<div class="ms"><span class="ms-k">前人冷却后他人跟风</span><span class="ms-v">首戳 ' + pct(follower[0].y) + ' · ' + (folCdAt ? ('第 ' + folCdAt + ' 戳冷却') : '6 戳内未冷却') + '</span></div>' +
      '<div class="ms"><span class="ms-k">全群起哄 · ' + winMin + ' 分钟消气</span><span class="ms-v">' + (grpCdAt ? ('第 ' + grpCdAt + ' 戳全群冷却') : (maxSteps + ' 戳内未全群冷却')) + '</span></div>';
  }

  for (const f of fields) {
    f.s.addEventListener('input', () => {
      const v = Number(f.s.value);
      f.n.value = f.decimals > 0 ? v.toFixed(f.decimals) : String(Math.round(v));
      renderChart();
      updateDirtyUI();
      renderPresets();
    });
    f.n.addEventListener('input', () => {
      const raw = Number(f.n.value);
      if (!Number.isFinite(raw)) return;
      const v = clamp(raw, f.min, f.max);
      f.s.value = f.decimals > 0 ? v.toFixed(f.decimals) : String(Math.round(v));
      renderChart();
      updateDirtyUI();
      renderPresets();
    });
    f.n.addEventListener('blur', () => {
      const raw = Number(f.n.value);
      const v = Number.isFinite(raw) ? clamp(raw, f.min, f.max) : Number(f.s.value);
      const formatted = f.decimals > 0 ? v.toFixed(f.decimals) : String(Math.round(v));
      f.n.value = formatted;
      f.s.value = formatted;
      renderChart();
      updateDirtyUI();
      renderPresets();
    });
  }

  function renderPresets() {
    const box = document.getElementById('presetChips');
    const hintEl = document.getElementById('presetCooldownHint');
    if (!box) return;
    const draft = readDraftCurve();
    const all = [...(Array.isArray(builtinPresets) ? builtinPresets : []), ...(Array.isArray(customPresets) ? customPresets : [])];
    let matchedHint = '';
    const html = ['<span class="preset-label">方案预设</span>'];
    for (const p of all) {
      const isMatch = p && p.params && sameCurve(draft, p.params);
      if (isMatch && p.cooldownHint) matchedHint = p.cooldownHint;
      const tip = [
        p.name,
        '初始 ' + pct(p.params.baseProbability),
        '个人 ' + Number(p.params.userDecayFactor).toFixed(2),
        '群 ' + Number(p.params.groupDecayFactor).toFixed(2),
        '阈值 ' + pct(p.params.cooldownThreshold),
        '窗口 ' + p.params.decayWindowMin + '分',
        p.cooldownHint || '',
      ].filter(Boolean).join(' · ');
      html.push(
        '<span class="preset-chip' + (isMatch ? ' active' : '') + '" data-preset-id="' + esc(p.id) + '" title="' + esc(tip) + '">' +
          '<span class="preset-chip-name">' + esc(p.name) + '</span>' +
          (p.builtin ? '' : '<button type="button" class="preset-chip-del" data-del-preset-id="' + esc(p.id) + '" title="删除自定义预设" aria-label="删除自定义预设">×</button>') +
        '</span>'
      );
    }
    box.innerHTML = html.join('');
    if (hintEl) {
      if (matchedHint) {
        hintEl.textContent = matchedHint + '（可在下方冷却时长设置中同步调整）';
        hintEl.hidden = false;
      } else {
        hintEl.hidden = true;
      }
    }
    box.querySelectorAll('.preset-chip').forEach((chip) => {
      chip.addEventListener('click', (ev) => {
        if (ev.target && ev.target.closest('.preset-chip-del')) return;
        const pid = chip.getAttribute('data-preset-id');
        const hit = all.find((x) => x.id === pid);
        if (!hit || !hit.params) return;
        applyCurveToControls(hit.params);
        renderPresets();
        if (sameCurve(readDraftCurve(), savedCurve)) {
          updateDirtyUI('已匹配当前生效参数（' + hit.name + '）');
        } else {
          updateDirtyUI('● 已载入预设「' + hit.name + '」，点击「保存参数」生效', 'dirty');
        }
      });
    });
    box.querySelectorAll('.preset-chip-del').forEach((btn) => {
      btn.addEventListener('click', async (ev) => {
        ev.stopPropagation();
        const pid = btn.getAttribute('data-del-preset-id');
        if (!pid) return;
        try {
          const res = await callExtAction('deleteCustomPreset', { id: pid });
          if (res && Array.isArray(res.customPresets)) {
            customPresets = res.customPresets;
            renderPresets();
            updateDirtyUI('已删除自定义预设');
            postResize();
          }
        } catch (e) {
          updateDirtyUI('删除失败：' + (e?.message || e), 'error');
        }
      });
    });
  }

  function setAddPresetOpen(open) {
    const toggleBtn = document.getElementById('btnAddPresetToggle');
    const inp = document.getElementById('presetNameInput');
    const okBtn = document.getElementById('btnConfirmAddPreset');
    const cancelBtn = document.getElementById('btnCancelAddPreset');
    if (!toggleBtn || !inp || !okBtn || !cancelBtn) return;
    toggleBtn.hidden = open;
    inp.hidden = !open;
    okBtn.hidden = !open;
    cancelBtn.hidden = !open;
    if (open) {
      inp.value = '';
      inp.focus();
    }
    postResize();
  }

  document.getElementById('btnAddPresetToggle').addEventListener('click', () => setAddPresetOpen(true));
  document.getElementById('btnCancelAddPreset').addEventListener('click', () => setAddPresetOpen(false));
  document.getElementById('presetNameInput').addEventListener('keydown', (ev) => {
    if (ev.key === 'Enter') document.getElementById('btnConfirmAddPreset').click();
    if (ev.key === 'Escape') setAddPresetOpen(false);
  });
  document.getElementById('btnConfirmAddPreset').addEventListener('click', async () => {
    const inp = document.getElementById('presetNameInput');
    const name = String(inp?.value || '').trim();
    if (!name) {
      updateDirtyUI('请先输入自定义预设名称', 'error');
      inp?.focus();
      return;
    }
    try {
      const res = await callExtAction('saveCustomPreset', { name, params: readDraftCurve() });
      if (res && Array.isArray(res.customPresets)) {
        customPresets = res.customPresets;
        setAddPresetOpen(false);
        renderPresets();
        updateDirtyUI('✓ 已保存自定义预设「' + name + '」', 'saved');
      }
    } catch (e) {
      updateDirtyUI('保存预设失败：' + (e?.message || e), 'error');
    }
  });

  function renderDashboard(data) {
    if (!data || !data.stats) return;
    const st = data.stats;
    const cfg = data.config || savedCurve;
    savedCurve = {
      baseProbability: cfg.baseProbability,
      userDecayFactor: cfg.userDecayFactor,
      groupDecayFactor: cfg.groupDecayFactor,
      cooldownThreshold: cfg.cooldownThreshold,
      decayWindowMin: cfg.decayWindowMin,
    };

    document.getElementById('syncPill').textContent = '已同步 ' + fmtTime(data.nowMs || Date.now());
    document.getElementById('cfgNote').textContent =
      '初始 ' + pct(cfg.baseProbability) +
      ' · 个人 ' + Number(cfg.userDecayFactor).toFixed(2) +
      ' · 群 ' + Number(cfg.groupDecayFactor).toFixed(2) +
      ' · 阈值 ' + pct(cfg.cooldownThreshold) +
      ' · 窗口 ' + cfg.decayWindowMin + '分';

    if (Array.isArray(data.builtinPresets) && data.builtinPresets.length > 0) {
      builtinPresets = data.builtinPresets;
    }
    if (Array.isArray(data.customPresets)) {
      customPresets = data.customPresets;
    }

    if (!dirty) applyCurveToControls(savedCurve);
    renderPresets();

    const rate = st.totalGroupPokes > 0 ? Math.round((st.skipped / st.totalGroupPokes) * 100) : 0;
    document.getElementById('kTotal').textContent = String(st.totalGroupPokes || 0);
    document.getElementById('kAllow').textContent = '放行 ' + (st.allowed || 0) + ' 次';
    document.getElementById('kSkip').textContent = String(st.skipped || 0);
    document.getElementById('kRate').textContent = '拦截率 ' + rate + '% · 回戳 ' + (st.pokeBacked || 0) + ' · 略过 ' + (st.skippedProbability || 0);
    document.getElementById('kCd').textContent = String((st.triggeredUserCooldown || 0) + (st.triggeredGroupCooldown || 0));
    document.getElementById('kCdSub').textContent = '个人 ' + (st.triggeredUserCooldown || 0) + ' · 全群 ' + (st.triggeredGroupCooldown || 0) + ' · 吐槽 ' + ((st.announcedUserCooldown || 0) + (st.announcedGroupCooldown || 0));
    document.getElementById('kEx').textContent = String((st.exemptedOwner || 0) + (st.exemptedName || 0) + (st.allowedWithUnread || 0));
    document.getElementById('kExSub').textContent = '主人 ' + (st.exemptedOwner || 0) + ' · 本人未读 ' + (st.allowedWithUnread || 0);

    const groups = Array.isArray(data.activeGroups) ? data.activeGroups : [];
    const gBox = document.getElementById('groupList');
    if (groups.length === 0) {
      gBox.innerHTML = '<div class="empty">当前没有活跃群戳记录</div>';
    } else {
      gBox.innerHTML = groups.map((g) => {
        const w = Math.max(4, Math.round(g.groupProb * 100));
        const fill = g.groupCooldownRemainSec > 0 ? 'var(--danger)' : (g.groupProb <= cfg.cooldownThreshold * 1.5 ? 'var(--c2)' : 'var(--c3)');
        const cdStr = g.groupCooldownRemainSec > 0 ? (' · 冷却剩 ' + g.groupCooldownRemainSec + 's') : '';
        const uStr = g.coolingUsers > 0 ? (' · ' + g.coolingUsers + '人冷却') : '';
        return '<div class="g-row">' +
          '<span class="g-key">' + esc(g.sessionKey) + '</span>' +
          '<div class="bar-wrap"><div class="bar-fill" style="width:' + w + '%;background:' + fill + '"></div></div>' +
          '<span class="g-meta">' + g.windowPokes + '戳 · ' + pct(g.groupProb) + cdStr + uStr + '</span>' +
        '</div>';
      }).join('');
    }

    const logs = Array.isArray(data.recentLogs) ? data.recentLogs : [];
    const lBox = document.getElementById('logList');
    if (logs.length === 0) {
      lBox.innerHTML = '<div class="empty">暂无群戳判定记录</div>';
    } else {
      lBox.innerHTML = logs.map((it) => {
        const cls = it.verdict === 'skip' ? 'skip' : (it.verdict === 'announce' ? 'announce' : (it.verdict === 'pokeback' ? 'pokeback' : 'allow'));
        const txt = it.verdict === 'skip' ? '拦截' : (it.verdict === 'announce' ? '吐槽' : (it.verdict === 'pokeback' ? '回戳' : '放行'));
        return '<div class="log-item">' +
          '<span class="mono">' + fmtTime(it.ts) + '</span>' +
          '<span class="badge ' + cls + '">' + txt + '</span>' +
          '<strong>' + esc(it.actor || '未知') + '</strong>' +
          '<span>' + esc(it.reason) + '</span>' +
        '</div>';
      }).join('');
    }
    postResize();
  }

  async function refresh() {
    try {
      const res = await callExtAction('fetchDashboardData', {});
      renderDashboard(res);
    } catch {
      document.getElementById('syncPill').textContent = '同步失败';
    }
  }

  document.getElementById('btnSave').addEventListener('click', async () => {
    const draft = readDraftCurve();
    document.getElementById('btnSave').disabled = true;
    try {
      const res = await callExtAction('saveCurveConfig', draft);
      if (res && res.config) {
        savedCurve = {
          baseProbability: res.config.baseProbability,
          userDecayFactor: res.config.userDecayFactor,
          groupDecayFactor: res.config.groupDecayFactor,
          cooldownThreshold: res.config.cooldownThreshold,
          decayWindowMin: res.config.decayWindowMin,
        };
        applyCurveToControls(savedCurve);
        updateDirtyUI('✓ 已保存并立即生效', 'saved');
        await refresh();
      }
    } catch (e) {
      updateDirtyUI('保存失败：' + (e?.message || e), 'error');
      document.getElementById('btnSave').disabled = false;
    }
  });

  document.getElementById('btnReset').addEventListener('click', () => {
    applyCurveToControls(savedCurve);
    renderPresets();
    updateDirtyUI('已重置为当前生效参数');
  });

  document.getElementById('btnDefaults').addEventListener('click', () => {
    applyCurveToControls(DEFAULT_CURVE);
    renderPresets();
    if (dirty) updateDirtyUI('● 已载入默认参数（日常均衡），点击「保存参数」生效', 'dirty');
  });

  document.getElementById('btnRefresh').addEventListener('click', refresh);
  document.getElementById('btnClear').addEventListener('click', async () => {
    try {
      await callExtAction('resetStats', {});
      await refresh();
    } catch {}
  });

  applyCurveToControls(savedCurve);
  renderPresets();
  refresh();
  setInterval(refresh, 10000);
</script>
</body>
</html>`;
}

export default {
  id: 'poke-guard',
  name: '群聊防狂戳节流',
  capsuleLabel: '防狂戳',
  version: '1.5.0',
  description: '0-Token 群聊戳一戳防刷屏节流扩展：个人热度×群氛围双因子递减概率 + 跌破阈值分级冷却（个人/全群）+ 动态滑动窗口消气 + 首戳 0-Token 受控回戳 + 有效未读发言免计个人衰减 + 主人自动豁免，内置可视化曲线调参、方案预设与自定义预设管理面板。',
  author: 'evencyan',
  license: 'MIT',
  module: 'behavior',
  tags: ['戳一戳', '拍一拍', '防刷屏', '节流', '省Token', '面板'],
  commands: [],
  settings: [
    {
      key: 'userCooldownSec',
      label: '个人冷却时长（秒）',
      type: 'number',
      default: 180,
      description: '个人概率跌破阈值后，对该成员静默多少秒（默认 180 秒；设为 0 关闭个人硬冷却）。',
    },
    {
      key: 'groupCooldownSec',
      label: '全群冷却时长（秒）',
      type: 'number',
      default: 300,
      description: '纯群氛围概率跌破阈值后，对全群非主人戳一戳静默多少秒（默认 300 秒；设为 0 关闭全群硬冷却）。',
    },
    {
      key: 'announceGroupCooldown',
      label: '全群冷却前吐槽一句',
      type: 'boolean',
      default: false,
      description: '开启后，触发全群冷却的那一下会放行并提示模型按人设简短吐槽“别再戳了”，说完立即进入全群冷却。',
    },
    {
      key: 'announceUserCooldown',
      label: '个人冷却前吐槽一句',
      type: 'boolean',
      default: false,
      description: '开启后，触发个人冷却时提示模型按人设简短吐槽对方（内置护栏：同一群每 10 分钟最多触发 1 次个人吐槽，防多人轮流刷吐槽）。',
    },
    {
      key: 'allowWithUnreadMessages',
      label: '本人有有效未读消息时放行',
      type: 'boolean',
      default: true,
      description: '开启后，仅当戳你的群友本人在当前未读中已有实质发言（自动过滤纯水词/表情）时直接放行，避免误拦“说完话顺手戳一下”；其他群友的未读消息或旧戳一戳不会触发此豁免。',
    },
    {
      key: 'firstPokeBackEnabled',
      label: '首戳无本人消息时 0-Token 自动回戳',
      type: 'boolean',
      default: false,
      description: '开启后，当某群友一段时间内首次纯戳（无本人有效未读、未处于冷却且群氛围尚清静）时，直接由宿主回戳对方而不唤醒大模型，并同步计入 u / g 衰减计数。',
    },
    {
      key: 'firstPokeBackCooldownMin',
      label: '个人首戳回戳冷却（分钟）',
      type: 'number',
      default: 30,
      description: '同一群友触发 0-Token 首戳回戳后，至少间隔多少分钟才会再次触发首戳回戳（默认 30 分钟，防止短滑窗过后反复白嫖回戳）。',
    },
    {
      key: 'firstPokeBackMaxGroupPokes',
      label: '首戳回戳群氛围上限（g ≤ N）',
      type: 'number',
      default: 2,
      description: '仅当当前窗口内群戳总次数 g 不超过该值时才允许首戳回戳（默认 2），防止全群轮流戳已变吵时继续给新人回戳正反馈。',
    },
    {
      key: 'exemptNames',
      label: '额外豁免群昵称（可选，逗号或换行分隔）',
      type: 'textarea',
      default: '',
      placeholder: '主人已自动豁免，此处仅用于额外豁免其他熟人昵称',
      description: '主人/副管理员与私聊已自动识别豁免，无需填写；如需额外放行其他特定群友可在此填写。',
    },
  ],
  setupGuide: async () => ({
    title: '群聊防狂戳监控与曲线调参',
    summary: '在上方可视化曲线面板中直接调节并保存衰减概率参数；下方仅保留冷却时长、吐槽开关与豁免名单设置。',
    panelAction: 'renderPanel',
    panelTitle: '🛡️ 防狂戳监控与衰减曲线',
    panelHeight: 560,
  }),
  actions: {
    renderPanel: {
      label: '渲染监控面板',
      hidden: true,
      run: async () => ({ html: buildPanelHtml() }),
    },
    fetchDashboardData: {
      label: '拉取面板数据',
      hidden: true,
      run: async ({ config } = {}) => buildDashboardSnapshot(config),
    },
    saveCurveConfig: {
      label: '保存衰减曲线参数',
      hidden: true,
      run: async ({ payload, config } = {}) => {
        const saved = writeCurveConfigToDisk(payload || {});
        return {
          ok: true,
          config: { ...normalizeConfig(config), ...saved },
          message: '衰减曲线参数已保存并立即生效',
        };
      },
    },
    saveCustomPreset: {
      label: '保存自定义预设',
      hidden: true,
      run: async ({ payload } = {}) => {
        const customPresets = saveCustomPreset(payload || {});
        return { ok: true, customPresets };
      },
    },
    deleteCustomPreset: {
      label: '删除自定义预设',
      hidden: true,
      run: async ({ payload } = {}) => {
        const customPresets = deleteCustomPreset(payload?.id);
        return { ok: true, customPresets };
      },
    },
    viewStats: {
      label: '查看节流统计',
      description: '查看群聊戳一戳双因子节流统计、各群实时氛围与最近判定记录',
      run: async ({ config } = {}) => {
        const snap = buildDashboardSnapshot(config);
        const st = snap.stats;
        const rate = st.totalGroupPokes > 0
          ? (Math.round((st.skipped / st.totalGroupPokes) * 100) + '%')
          : '0%';
        const lines = [
          '📊 群聊防狂戳统计：共收到 ' + st.totalGroupPokes + ' 次群戳 | 已拦截 ' + st.skipped + ' 次（拦截率 ' + rate + '）| 放行 ' + st.allowed + ' 次',
          '• 拦截明细：个人冷却 ' + st.skippedUserCooldown + ' 次 / 全群冷却 ' + st.skippedGroupCooldown + ' 次 / 概率略过 ' + st.skippedProbability + ' 次 / 首戳回戳 ' + (st.pokeBacked || 0) + ' 次',
          '• 冷却触发：个人冷却 ' + st.triggeredUserCooldown + ' 次（吐槽 ' + st.announcedUserCooldown + ' 次） / 全群冷却 ' + st.triggeredGroupCooldown + ' 次（吐槽 ' + st.announcedGroupCooldown + ' 次）',
          '• 豁免直通：主人自动豁免 ' + st.exemptedOwner + ' 次 / 名单豁免 ' + st.exemptedName + ' 次 / 本人未读 ' + st.allowedWithUnread + ' 次',
        ];
        if (snap.activeGroups.length > 0) {
          lines.push('', '🔥 当前活跃群氛围：');
          for (const g of snap.activeGroups.slice(0, 8)) {
            const cdText = g.groupCooldownRemainSec > 0 ? (' | 全群冷却剩 ' + g.groupCooldownRemainSec + 's') : '';
            lines.push('  - ' + g.sessionKey + '：窗口内 ' + g.windowPokes + ' 戳 · 当前群氛围概率 ' + formatPct(g.groupProb) + cdText);
          }
        }
        if (snap.recentLogs.length > 0) {
          lines.push('', '🕒 最近记录（最多 12 条）：');
          for (const item of snap.recentLogs.slice(0, 12)) {
            const badge = item.verdict === 'skip' ? '🚫 拦截' : (item.verdict === 'announce' ? '💬 吐槽' : (item.verdict === 'pokeback' ? '👉 回戳' : '✅ 放行'));
            lines.push('[' + formatTime(item.ts) + '] ' + badge + ' | ' + item.sessionKey + ' | ' + (item.actor || '未知') + ' | ' + item.reason);
          }
        }
        return { message: lines.join('\n') };
      },
    },
    resetStats: {
      label: '清空冷却与统计',
      description: '重置所有群聊/成员的滑动窗口、冷却计时器及拦截统计',
      run: async () => {
        resetInternalState({ persist: true });
        return { message: '已清空所有群聊戳一戳滑动窗口、冷却状态与统计' };
      },
    },
  },
  hooks: {
    onBeforeWake: async (ctx) => evaluatePokeWake(ctx),
  },
};

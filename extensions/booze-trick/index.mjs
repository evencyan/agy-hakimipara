const EXTENSION_META = Object.freeze({
  id: 'booze-trick',
  name: '酒鬼酒诡（群聊同人版）',
  capsuleLabel: '酒鬼酒诡',
  version: '1.0.0',
});

import { spawn } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));

const SANDBOX_HOME = process.env.HOME || process.env.USERPROFILE || os.homedir();
const STORE_FILE = path.join(SANDBOX_HOME, 'booze-trick-state.json');
const LUCK_STORE_FILE = path.join(SANDBOX_HOME, 'daily-luck-state.json');
const BAN_STORE_FILE = path.join(SANDBOX_HOME, 'group-ban-state.json');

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
  return path.resolve(__dirname, '..', 'state');
}

const DATA_STATE_DIR = resolveDataStateDir();
const DATA_ROOT_DIR = path.dirname(DATA_STATE_DIR);
const EXTENSIONS_DIR = path.join(DATA_ROOT_DIR, 'extensions');
const BRIDGE_CONFIG_FILE = path.join(DATA_ROOT_DIR, 'config.json');
const RENDER_SCRIPT = path.join(__dirname, 'assets', 'render_booze_card.py');

const CHALLENGE_TIMEOUT_MS = 60_000;
const CANCEL_REQUEST_TIMEOUT_MS = 30_000;
const MIN_LUCK_SCORE = -100;
const MAX_LUCK_SCORE = 100;
const DEFAULT_STANDALONE_POINTS = 100;
const MAX_STANDALONE_POINTS = 9999;
const DEBT_COMEBACK_BONUS = 3;
const LUCK_DETECT_TTL_MS = 15_000;
const BOT_META_TTL_MS = 30_000;

const activeTimers = new Map();
let luckDetectCache = { checkedAt: 0, available: false };
let botMetaCache = { checkedAt: 0, selfIds: new Set(), nameHints: ['猫猫', '小猫'] };
let identityMapCache = { checkedAt: 0, wxToQq: new Map() };

// 与 group-duel / daily-luck 共用同一套绑定、群成员与人品账户规则。
function loadCrossPlatformIdentityMap() {
  const now = Date.now();
  if (identityMapCache.checkedAt > 0 && (now - identityMapCache.checkedAt) < LUCK_DETECT_TTL_MS) {
    return identityMapCache.wxToQq;
  }
  const wxToQq = new Map();
  const cfg = readJsonSafe(BRIDGE_CONFIG_FILE) || {};
  const idMapRaw = readJsonSafe(path.join(DATA_STATE_DIR, 'wechat-id-map.json')) || {};
  const idEntries = (idMapRaw.entries && typeof idMapRaw.entries === 'object') ? idMapRaw.entries : idMapRaw;

  const collectWxTokens = (rawRef) => {
    const clean = String(rawRef ?? '').trim().replace(/^wechat:(?:private:)?/i, '').replace(/^private:/i, '').trim();
    const out = new Set();
    if (!clean) return out;
    out.add(clean);
    out.add(clean.toLowerCase());
    if (idEntries && typeof idEntries === 'object') {
      for (const [k, entry] of Object.entries(idEntries)) {
        if (!entry || typeof entry !== 'object' || entry.is_group === true || String(k).startsWith('g:')) continue;
        const cands = [entry.id, entry.wxid, entry.wechatId, entry.key, entry.raw_id, entry.rawId]
          .map((v) => String(v ?? '').trim())
          .filter(Boolean);
        if (cands.some((c) => c === clean || c.toLowerCase() === clean.toLowerCase())) {
          for (const c of cands) {
            out.add(c);
            out.add(c.toLowerCase());
          }
        }
      }
    }
    return out;
  };

  const bind = (qqRaw, wxRaw) => {
    const qq = String(qqRaw ?? '').trim().replace(/^qq:(?:private:)?/i, '').replace(/^private:/i, '').trim();
    if (!/^\d{4,20}$/.test(qq)) return;
    for (const tok of collectWxTokens(wxRaw)) {
      if (!wxToQq.has(tok)) wxToQq.set(tok, qq);
    }
  };

  if (cfg.ownerQQ && cfg.wechat?.ownerWechatId) {
    bind(cfg.ownerQQ, cfg.wechat.ownerWechatId);
  }
  if (Array.isArray(cfg.socialV2?.identityLinks)) {
    for (const link of cfg.socialV2.identityLinks) {
      if (link && link.enabled !== false) bind(link.qq ?? link.qqId, link.wechat ?? link.wechatId ?? link.wx);
    }
  }
  for (const groups of [cfg.socialV2?.memoryV2?.linkedGroups, cfg.socialV2?.linkedGroups]) {
    if (!Array.isArray(groups)) continue;
    for (const grp of groups) {
      if (!grp || grp.enabled === false || !Array.isArray(grp.memberAliases)) continue;
      for (const a of grp.memberAliases) {
        if (a && a.qqUserId && a.wxUserId) bind(a.qqUserId, a.wxUserId);
      }
    }
  }
  identityMapCache = { checkedAt: now, wxToQq };
  return wxToQq;
}

function resolveCanonicalUserKey(sessionKey, userId, config = null) {
  const platform = detectPlatform(sessionKey);
  const uid = String(userId ?? '').trim();
  if (!uid) return `${platform}:`;
  if (config?.syncCrossPlatformIdentity !== false && platform === 'wechat') {
    const wxToQq = loadCrossPlatformIdentityMap();
    const qqUid = wxToQq.get(uid) || wxToQq.get(uid.toLowerCase());
    if (qqUid) return `qq:${qqUid}`;
  }
  return `${platform}:${uid}`;
}

const LUCK_TIERS = [
  { min: -100, max: -100, label: '地心非酋' },
  { min: -99, max: -51, label: '破产' },
  { min: -50, max: -21, label: '血亏' },
  { min: -20, max: -1, label: '欠运' },
  { min: 0, max: 0, label: '非酋' },
  { min: 1, max: 15, label: '极凶' },
  { min: 16, max: 30, label: '凶' },
  { min: 31, max: 45, label: '小凶' },
  { min: 46, max: 60, label: '正常' },
  { min: 61, max: 75, label: '吉' },
  { min: 76, max: 90, label: '大吉' },
  { min: 91, max: 99, label: '欧皇' },
  { min: 100, max: 100, label: '天选欧皇' },
];

function getBeijingDateKey(nowMs = Date.now()) {
  const shifted = new Date(nowMs + 8 * 3_600_000);
  const y = shifted.getUTCFullYear();
  const m = String(shifted.getUTCMonth() + 1).padStart(2, '0');
  const d = String(shifted.getUTCDate()).padStart(2, '0');
  return `${y}-${m}-${d}`;
}

function detectPlatform(sessionKey) {
  return String(sessionKey || '').toLowerCase().startsWith('wechat:') ? 'wechat' : 'qq';
}

function readJsonSafe(filePath) {
  try {
    if (!fs.existsSync(filePath)) return null;
    return JSON.parse(fs.readFileSync(filePath, 'utf8').replace(/^\uFEFF/, ''));
  } catch {
    return null;
  }
}

function readJsonStrict(filePath) {
  let raw;
  try {
    raw = fs.readFileSync(filePath, 'utf8');
  } catch (err) {
    if (err && err.code === 'ENOENT') return { exists: false, data: null };
    throw err;
  }
  return { exists: true, data: JSON.parse(raw.replace(/^\uFEFF/, '')) };
}

function writeJsonAtomic(file, value) {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  const tmp = `${file}.${process.pid}.${crypto.randomUUID()}.tmp`;
  try {
    fs.writeFileSync(tmp, `${JSON.stringify(value, null, 2)}\n`, { mode: 0o600 });
    fs.renameSync(tmp, file);
  } catch (err) {
    try { fs.unlinkSync(tmp); } catch {}
    throw err;
  }
}

/**
 * 轻量缓存检测今日人品（daily-luck）插件是否已安装且启用。
 * 已安装时仅每 15 秒校验一次，热路径零额外磁盘 I/O。
 */
function isDailyLuckInstalled({ bypassCache = false } = {}) {
  const now = Date.now();
  const skipCache = bypassCache || process.env.BOOZE_TRICK_NO_DETECT_CACHE === '1';
  if (!skipCache && luckDetectCache.checkedAt > 0 && (now - luckDetectCache.checkedAt) < LUCK_DETECT_TTL_MS) {
    return luckDetectCache.available;
  }

  let available = false;
  const extState = readJsonSafe(path.join(DATA_STATE_DIR, 'extensions-state.json'));
  const disabled = Array.isArray(extState?.disabled) ? extState.disabled : [];
  if (!disabled.includes('daily-luck')) {
    available = fs.existsSync(path.join(EXTENSIONS_DIR, 'daily-luck', 'index.mjs'))
      || fs.existsSync(path.join(EXTENSIONS_DIR, 'daily-luck', 'index.js'))
      || fs.existsSync(path.join(EXTENSIONS_DIR, 'daily-luck.mjs'))
      || fs.existsSync(path.join(EXTENSIONS_DIR, 'daily-luck.js'));
  }

  luckDetectCache = { checkedAt: now, available };
  return available;
}

let lastValidBanStore = null;
function checkBanStoreActive(banStore, sessionKey, uid) {
  if (!banStore || typeof banStore !== 'object') return false;
  const now = Date.now();
  const active = (rec) => Boolean(rec && (!rec.expiresAt || Number(rec.expiresAt) <= 0 || Number(rec.expiresAt) > now));
  return active(banStore.groups?.[sessionKey]?.[uid]) || active(banStore.global?.[uid]);
}

function isUserBannedByGroupBan(sessionKey, userId, isOwner) {
  if (isOwner) return false;
  const uid = String(userId ?? '').trim();
  if (!uid) return false;
  let rawText;
  try {
    rawText = fs.readFileSync(BAN_STORE_FILE, 'utf8');
  } catch (err) {
    if (err?.code === 'ENOENT') {
      lastValidBanStore = null;
      return false;
    }
    if (!lastValidBanStore) return true;
    return checkBanStoreActive(lastValidBanStore, sessionKey, uid);
  }
  try {
    const parsed = JSON.parse(rawText.replace(/^\uFEFF/, ''));
    if (parsed && typeof parsed === 'object' && !Array.isArray(parsed)) {
      lastValidBanStore = parsed;
      return checkBanStoreActive(parsed, sessionKey, uid);
    }
  } catch {
    // 封禁状态解析异常时回退历史有效快照；冷启动无快照时按 fail-closed 跳过
  }
  if (!lastValidBanStore) return true;
  return checkBanStoreActive(lastValidBanStore, sessionKey, uid);
}

function normalizeNamePriority(config) {
  const v = String(config?.namePriority || 'group_card').trim();
  if (v === 'remark' || v === 'group_card_then_remark' || v === 'group_card') return v;
  return 'group_card';
}

async function fetchLiveGroupMembers(getGroupMembers) {
  if (typeof getGroupMembers !== 'function') return [];
  try {
    const list = await getGroupMembers();
    return Array.isArray(list) ? list : [];
  } catch {
    return [];
  }
}

function isGroupAdminMember(liveMembers, uid) {
  if (!uid || !Array.isArray(liveMembers) || liveMembers.length === 0) return false;
  for (const m of liveMembers) {
    if (!m || typeof m !== 'object') continue;
    const mid = String(m.userId ?? m.user_id ?? m.id ?? '').trim();
    if (mid !== uid) continue;
    const role = String(m.role ?? m.groupRole ?? '').trim().toLowerCase();
    if (role === 'admin' || role === 'owner') return true;
  }
  return false;
}

function collectKnownMembers(sessionKey, config = null, currentSender = null, liveMembers = null) {
  const platform = detectPlatform(sessionKey);
  const mode = normalizeNamePriority(config);
  const GENERIC_PRIVATE_NAMES = new Set(['私聊', '好友', '未知', '匿名群友']);
  const isPrivateSession = /(?:^|:)private:/i.test(String(sessionKey || ''));
  const byId = new Map();
  const add = (uid, name, priority = 0, inCurrentSession = false) => {
    const id = String(uid ?? '').trim();
    if (!id) return;
    let rec = byId.get(id);
    if (!rec) {
      rec = { id, names: new Set(), primaryName: '', priority: -1, inCurrentSession: false };
      byId.set(id, rec);
    }
    if (inCurrentSession) rec.inCurrentSession = true;
    const clean = String(name ?? '').trim();
    if (clean && !(isPrivateSession && GENERIC_PRIVATE_NAMES.has(clean))) {
      rec.names.add(clean);
      const effPriority = clean === id ? 0 : priority;
      if (effPriority >= rec.priority || !rec.primaryName) {
        rec.primaryName = clean;
        rec.priority = effPriority;
      }
    }
  };

  const pCurrent = mode === 'group_card_then_remark' ? 5 : 4;
  const pSession = mode === 'group_card_then_remark' ? 4 : 3;
  const pNick = mode === 'group_card_then_remark' ? 3 : 2;
  const pRemark = mode === 'remark' ? 5 : (mode === 'group_card_then_remark' ? 2 : 0);

  if (currentSender?.userId != null) {
    add(currentSender.userId, currentSender.name || '', pCurrent, true);
  }

  if (Array.isArray(liveMembers)) {
    for (const m of liveMembers) {
      if (!m || typeof m !== 'object') continue;
      const mid = m.userId ?? m.user_id ?? m.id;
      if (mid == null) continue;
      const card = String(m.card ?? m.groupCard ?? m.displayName ?? m.name ?? '').trim();
      const nick = String(m.nickname ?? m.nick ?? '').trim();
      if (card) add(mid, card, pSession, true);
      if (nick) add(mid, nick, pNick, true);
    }
  }

  const sv2 = readJsonSafe(path.join(DATA_STATE_DIR, 'social-v2.json'));
  const conv = sv2?.conversations?.[sessionKey];
  if (conv) {
    for (const pool of [conv.recentMessages, conv.unread]) {
      if (!Array.isArray(pool)) continue;
      for (const m of pool) {
        if (m && !m.isSelf && m.userId != null) add(m.userId, m.sender, pSession, true);
      }
    }
  }
  const luck = readJsonSafe(LUCK_STORE_FILE);
  if (luck?.groups?.[sessionKey]?.entries) {
    for (const item of Object.values(luck.groups[sessionKey].entries)) {
      if (item && item.id) add(item.id, item.name, 1, true);
    }
  }
  const cc = readJsonSafe(path.join(DATA_STATE_DIR, 'contacts-cache.json'));
  if (Array.isArray(cc?.friends)) {
    for (const f of cc.friends) {
      if (!f || f.user_id == null) continue;
      if (f.platform && String(f.platform).toLowerCase() !== platform) continue;
      const fid = String(f.user_id).trim();
      if (!byId.has(fid)) continue;
      if (pRemark > 0 && f.remark) add(fid, f.remark, pRemark, true);
      if (f.nickname) add(fid, f.nickname, pNick, true);
    }
  }
  return byId;
}

function resolveDisplayName(sessionKey, userId, config = null, senderName = '', liveMembers = null) {
  const uid = String(userId ?? '').trim();
  if (!uid) return '匿名群友';
  const currentSender = { userId: uid, name: senderName || '' };
  const members = collectKnownMembers(sessionKey, config, currentSender, liveMembers);
  return members.get(uid)?.primaryName || (/(?:^|:)private:/i.test(String(sessionKey || '')) ? '玩家' : '匿名群友');
}

function resolveMemberTarget(rawTarget, sessionKey, config = null, liveMembers = null) {
  const cleaned = String(rawTarget || '').trim().replace(/^[@＠]+/, '').trim();
  if (!cleaned) return { ok: false, error: '请先 @一位群友再发起拼酒哦' };
  const members = collectKnownMembers(sessionKey, config, null, liveMembers);
  const hasLiveList = Array.isArray(liveMembers) && liveMembers.length > 0;
  const liveIdSet = hasLiveList
    ? new Set(liveMembers.map((m) => String(m?.userId ?? m?.user_id ?? m?.id ?? '').trim()).filter(Boolean))
    : null;
  if (/^\d{5,20}$/.test(cleaned) || /^wxid_[a-zA-Z0-9_-]+$/.test(cleaned)) {
    if (hasLiveList) {
      if (!liveIdSet.has(cleaned)) {
        return { ok: false, error: '对方不在本群中哦，只能向本群群友发起拼酒' };
      }
    } else if (!members.has(cleaned)) {
      return { ok: false, error: '未找到这位群友，让对方先在群里说句话吧' };
    }
    return { ok: true, id: cleaned, name: members.get(cleaned)?.primaryName || cleaned, liveVerified: hasLiveList };
  }
  const lower = cleaned.toLowerCase();
  const exact = [];
  const partial = [];
  for (const rec of members.values()) {
    if (!rec.inCurrentSession) continue;
    if (hasLiveList && !liveIdSet.has(rec.id)) continue;
    let ex = false;
    let pt = false;
    for (const nm of rec.names) {
      const nl = nm.toLowerCase();
      if (nl === lower) ex = true;
      else if (nl.includes(lower)) pt = true;
    }
    if (ex) exact.push(rec);
    else if (pt) partial.push(rec);
  }
  const hits = exact.length > 0 ? exact : partial;
  if (hits.length === 1) return { ok: true, id: hits[0].id, name: hits[0].primaryName || hits[0].id, liveVerified: hasLiveList };
  if (hits.length > 1) return { ok: false, error: `「${cleaned}」匹配到好几个人啦，请直接 @对方 或填 QQ 号` };
  return { ok: false, error: `未找到群友「${cleaned}」呢，让对方先在群里说句话吧` };
}
function loadBotMeta() {
  const now = Date.now();
  if (botMetaCache.checkedAt > 0 && (now - botMetaCache.checkedAt) < BOT_META_TTL_MS) {
    return botMetaCache;
  }
  const selfIds = new Set();
  const hints = new Set(['猫猫', '小猫', '哈基米', '机器人']);
  const sv2 = readJsonSafe(path.join(DATA_STATE_DIR, 'social-v2.json'));
  if (sv2?.selfId) {
    const sid = String(sv2.selfId).trim();
    if (sid) {
      selfIds.add(sid);
      hints.add(sid);
    }
  }
  if (sv2?.selfNickname) hints.add(String(sv2.selfNickname).trim());
  const roleState = readJsonSafe(path.join(DATA_STATE_DIR, 'role-state.json'));
  if (roleState?.role) hints.add(String(roleState.role).trim());
  const cfg = readJsonSafe(BRIDGE_CONFIG_FILE);
  if (cfg?.wechat?.selfName) hints.add(String(cfg.wechat.selfName).trim());
  const wakeNames = cfg?.socialV2?.wake?.botNames;
  if (Array.isArray(wakeNames)) {
    for (const n of wakeNames) {
      const clean = String(n || '').trim();
      if (clean) hints.add(clean);
    }
  }
  botMetaCache = {
    checkedAt: now,
    selfIds,
    tavernName: [roleState?.role, sv2?.selfNickname]
      .find((value) => typeof value === 'string' && value.trim()) || '老板娘哈基米',
    nameHints: [...hints].filter(Boolean),
  };
  return botMetaCache;
}

function recordSelfIdsFromMentions(mentions) {
  if (!Array.isArray(mentions) || mentions.length === 0) return [];
  const meta = loadBotMeta();
  const selfMentions = [];
  for (const m of mentions) {
    if (!m || m.isSelf !== true) continue;
    selfMentions.push(m);
    for (const raw of [m.userId, m.qq, m.id]) {
      const sid = String(raw ?? '').trim();
      if (sid && sid !== 'undefined' && sid !== 'null') {
        meta.selfIds.add(sid);
      }
    }
    for (const rawName of [m.name, m.card, m.nickname]) {
      const cleanName = String(rawName ?? '').trim();
      if (cleanName && !meta.nameHints.includes(cleanName)) {
        meta.nameHints.push(cleanName);
      }
    }
  }
  return selfMentions;
}

function isBotSelfTarget({ targetRaw = '', targetId = '', targetName = '', mentions = [] } = {}) {
  const selfMentions = recordSelfIdsFromMentions(mentions);
  const meta = loadBotMeta();
  const tid = String(targetId || '').trim();
  const rawClean = String(targetRaw || '').trim().replace(/^[@＠]+/, '').trim();
  const tName = String(targetName || '').trim();

  if (tid) {
    if (tid.toLowerCase() === 'self' || meta.selfIds.has(tid)) return true;
    for (const m of selfMentions) {
      if ([m.userId, m.qq, m.id].some((v) => v != null && String(v).trim() === tid)) {
        return true;
      }
    }
    // 若用户实际 @ 了机器人（存在 isSelf 提及且无指向 tid 的非 self 提及），且输入文本匹配机器人提及名，仍判为机器人自身
    if (selfMentions.length > 0 && rawClean) {
      const hasExplicitNonSelfTarget = Array.isArray(mentions) && mentions.some(
        (m) => m && !m.isSelf && [m.userId, m.qq, m.id].some((v) => v != null && String(v).trim() === tid),
      );
      if (!hasExplicitNonSelfTarget) {
        const rawLower = rawClean.toLowerCase();
        for (const m of selfMentions) {
          for (const v of [m.userId, m.qq, m.id, m.name, m.card, m.nickname]) {
            const s = String(v ?? '').trim().toLowerCase();
            if (s && s === rawLower) return true;
          }
        }
      }
    }
    // 已可靠解析出真实群友 ID，跳过 nameHints 兜底，避免群名片含「猫猫/小猫/哈基米」的群友被误判
    return false;
  }

  const lowerCandidates = new Set([rawClean, tName].map((s) => s.toLowerCase()).filter(Boolean));
  for (const c of lowerCandidates) {
    if (meta.selfIds.has(c)) return true;
    if (meta.nameHints.some((h) => String(h || '').trim().toLowerCase() === c)) return true;
  }
  for (const m of selfMentions) {
    for (const v of [m.userId, m.qq, m.id, m.name, m.card, m.nickname]) {
      const s = String(v ?? '').trim().toLowerCase();
      if (s && lowerCandidates.has(s)) return true;
    }
  }
  return false;
}

function getTierLabel(score) {
  for (const t of LUCK_TIERS) {
    if (score >= t.min && score <= t.max) return t.label;
  }
  return score > 100 ? '超神' : '正常';
}

function resolveLuckAccountKey(sessionKey, userId, luck, config = null) {
  const platform = detectPlatform(sessionKey);
  const uid = String(userId ?? '').trim();
  const rawKey = `${platform}:${uid}`;
  if (config?.syncCrossPlatformIdentity === false) return rawKey;
  const canonKey = resolveCanonicalUserKey(sessionKey, uid, config);
  if (luck?.users?.[canonKey]) return canonKey;
  if (luck?.users?.[rawKey]) return rawKey;
  return canonKey;
}

function resolveEffectiveLuckKey(sessionKey, userId, luck, config = null, preferredKey = '') {
  if (preferredKey && luck?.users?.[preferredKey]) return preferredKey;
  return resolveLuckAccountKey(sessionKey, userId, luck, config);
}

function recalcLuckKing(grp) {
  if (!grp || !grp.entries) return;
  const list = Object.values(grp.entries);
  if (list.length === 0) {
    grp.kingId = '';
    grp.kingScore = -9999;
    return;
  }
  list.sort((a, b) => (b.score - a.score) || ((a.joinedAt || 0) - (b.joinedAt || 0)));
  grp.kingId = list[0].id;
  grp.kingScore = list[0].score;
}

// 可调参数只有一份范围与默认值，直调钩子和控制台保存走同一套校验。
function numberField(key, label, initial, min, max, step = 1) {
  return { key, label, type: 'number', default: initial, min, max, step };
}

function selectField(key, label, initial, choices) {
  const options = choices.map(([value, title]) => ({ value, label: title }));
  return { key, label, type: 'select', default: initial, options };
}

const settings = [
  { key: 'enableBattleCard', label: '启用像素酒馆战况卡', type: 'boolean', default: true,
    description: '仅向 QQ 群推图。缺少字体、Pillow 或推送不可用时，改用文字战报。' },
  { key: 'allowLanHttpOneBot', label: '允许明文 HTTP 推送到内网 OneBot', type: 'boolean', default: false,
    description: '开启后，战况、超时播报和访问令牌可能以明文在内网传输。建议使用回环地址或 HTTPS。' },
  { key: 'botTavernName', label: '酒馆老板娘称呼', type: 'text', default: '',
    description: '留空跟随当前人设，读取不到时使用「老板娘哈基米」。' },
  numberField('baseMaxDrunk', '基础酒量上限', 20, 12, 40, 2),
  numberField('baseChips', '初始换酒筹码', 3, 0, 8),
  numberField('maxHandSize', '手牌上限', 4, 1, 4),
  numberField('turnTimeoutSec', '单步超时秒数', 120, 30, 300, 10),
  selectField('pvpLevelMode', '双人酒量等级规则', 'fair', [
    ['fair', '公平 · 等级仅作展示'], ['avg_scale', '对称 · 同享平均等级'], ['individual', '成长 · 低等级补偿筹码'],
  ]),
  { key: 'enableDailyLuckLink', label: '联动今日人品', type: 'boolean', default: true,
    description: '关闭或未安装时改用本群独立酒馆积分。无押注的单人局不修改积分。' },
  numberField('minStake', '双人最小赌注', 5, 1, 200),
  numberField('maxStake', '双人最大赌注', 20, 1, 200),
  numberField('defaultStake', '双人默认赌注', 10, 1, 200),
  selectField('overkillStakeMultiplier', '超醉绝杀赌注倍率', '1.5',
    ['1', '1.25', '1.5', '2'].map((value) => [value, `×${value}`])),
  { key: 'enablePveLuckBet', label: '允许单人押今日人品', type: 'boolean', default: true },
  numberField('pveDailyLuckLimit', '每日单人押人品次数（0 禁用）', 1, 0, 10),
  numberField('pveMaxLuckStake', '单人单局押注上限', 20, 5, 100),
  numberField('maxDailyPvpPerUser', '每人每日双人局上限', 8, 1, 30),
  selectField('namePriority', '成员显示名优先策略', 'group_card', [
    ['group_card', '仅群名片和昵称'], ['group_card_then_remark', '群名片和昵称优先，找不到用备注'],
    ['remark', '好友备注优先（会公开备注）'],
  ]),
  { key: 'syncCrossPlatformIdentity', label: '同步已绑定的 QQ 和微信身份', type: 'boolean', default: true,
    description: '同一身份共享酒量等级、人品账户和每日次数。' },
];

const clamp = (value, min, max) => Math.max(min, Math.min(max, value));
const signed = (n) => n > 0 ? `+${n}` : String(n);
const pick = (items) => items[Math.floor(Math.random() * items.length)];

function normalizeConfig(raw = {}) {
  const result = {};
  for (const field of settings) {
    const value = raw?.[field.key] ?? field.default;
    let normalized = field.default;
    if (field.type === 'number' && value !== '' && Number.isFinite(Number(value))) {
      normalized = clamp(Math.round(Number(value)), field.min, field.max);
    } else if (field.type === 'boolean' && typeof value === 'boolean') {
      normalized = value;
    } else if (field.type === 'select' && field.options.some((o) => o.value === String(value))) {
      normalized = String(value);
    } else if (field.type === 'text' && typeof value === 'string') {
      normalized = value.trim();
    }
    result[field.key] = normalized;
  }
  result.maxStake = Math.max(result.minStake, result.maxStake);
  result.defaultStake = clamp(result.defaultStake, result.minStake, result.maxStake);
  return result;
}

function safeName(raw) {
  const text = String(raw ?? '').replace(/[\x00-\x1f\x7f\u202a-\u202e\u2066-\u2069]/g, ' ')
    .replaceAll('[', '［').replaceAll(']', '］').trim();
  return Array.from(text).slice(0, 32).join('') || '匿名群友';
}

function loadStore() {
  const { exists, data } = readJsonStrict(STORE_FILE);
  const today = getBeijingDateKey();
  if (exists && (!data || typeof data !== 'object' || Array.isArray(data))) throw new Error('酒馆存档格式无效');
  const store = data ?? { version: 1 };
  for (const key of ['active', 'profiles', 'stats']) {
    if (store[key] != null && (typeof store[key] !== 'object' || Array.isArray(store[key]))) {
      throw new Error('酒馆记录格式无效');
    }
    store[key] = Object.assign(Object.create(null), store[key]);
  }
  if (store.daily?.date !== today) store.daily = { date: today };
  store.daily.pvp ??= {};
  store.daily.pve ??= {};
  return store;
}

function saveStore(store) {
  store.updatedAt = Date.now();
  writeJsonAtomic(STORE_FILE, store);
}

function expForLevel(lv) {
  return Math.round(35 * (lv - 1) + 15 * (lv - 1) * (lv - 2) / 2);
}

function levelOf(exp = 0) {
  let lv = 1;
  while (lv < 20 && exp >= expForLevel(lv + 1)) lv++;
  return lv;
}

function titleOf(lv) {
  if (lv >= 15) return '万魔殿酒神';
  if (lv >= 10) return '地狱酒鬼';
  if (lv >= 6) return '千杯不倒';
  return lv >= 3 ? '微醺常客' : '一杯倒';
}

function calcLevelBonus(lv) {
  return {
    maxDrunkBonus: Math.min(10, Math.floor((lv - 1) / 2) * 2),
    chipsBonus: Math.min(2, Math.floor((lv - 1) / 4)),
    startHandCount: lv >= 6 ? 2 : 1,
  };
}

const BADGES = Object.freeze({
  hell_slayer: '地狱踢馆王',
  overkill_master: '超醉终结者',
  iron_stomach: '铁胃硬汉',
  sweet_kiss: '善意之吻',
  clutch_survivor: '命悬一线',
});

function profileBadges(profile) {
  if (!Array.isArray(profile.badges)) return [];
  return [...new Set(profile.badges.filter((code) => typeof code === 'string' && Object.hasOwn(BADGES, code)))];
}

function getProfile(store, player) {
  const profile = store.profiles[player.key] ??= { exp: 0, wins: 0, losses: 0 };
  profile.name = player.name;
  profile.badges = profileBadges(profile);
  return profile;
}

function unlockBadge(store, match, idx, code) {
  const player = match.players[idx];
  if (player.bot) return;
  const { badges } = getProfile(store, player);
  if (badges.includes(code)) return;
  badges.push(code);
  // 若这一步直接终局，随裁决保存尚未返回的单杯提示，重放时无需再次授予。
  (match.badgeNotices ??= []).push({ idx, code });
}

function appendBadgeNotices(match, lines) {
  for (const { idx, code } of match.badgeNotices ?? []) {
    lines.push(`🏅 解锁酒馆记录 · [${match.players[idx].name}] 获得「${BADGES[code]}」`);
  }
  delete match.badgeNotices;
}

function addExp(store, player, amount, lines) {
  if (player.bot || amount <= 0) return;
  const profile = getProfile(store, player);
  const previous = levelOf(profile.exp);
  profile.exp = (Number(profile.exp) || 0) + amount;
  profile.lv = levelOf(profile.exp);
  player.lv = profile.lv; // 徽章即时更新，数值加成仍以开局时为准。
  if (profile.lv > previous) lines.push(`★ ${player.name} 酒量升级！LV.${profile.lv} ${titleOf(profile.lv)}`);
}

function statsFor(store, sessionKey, player) {
  const group = store.stats[sessionKey] ??= {};
  const stats = group[player.id] ??= { wins: 0, losses: 0, overkills: 0, points: DEFAULT_STANDALONE_POINTS };
  stats.name = player.name;
  return stats;
}

// 酒池、卡牌和场规是规则说明、战报与判定的共同来源。
const DRINKS = {
  water:       { name: '气泡水', baseDeg: -3, weight: 16 },
  beer:        { name: '果啤', baseDeg: 2, weight: 22 },
  plum:        { name: '梅酒', baseDeg: 4, weight: 24 },
  gin:         { name: '金酒', baseDeg: 6, weight: 20 },
  vodka:       { name: '烈酒', baseDeg: 8, weight: 12 },
  hell_spirit: { name: '地狱生命之水', baseDeg: 9, weight: 6 },
};

const CARDS = {
  check:        { name: '查验', cmd: '查验', req: 1, targets: 1, help: '翻开一杯，重复查验不耗牌' },
  sober:        { name: '醒酒', cmd: '醒酒', req: 2, targets: 0, help: '醉度 -6，酒量上限 -2，最低 8' },
  double_drink: { name: '双饮', cmd: '双饮', req: 3, targets: 2, ends: true, full: true, help: '满桌时依次喝两杯，对手喝末杯' },
  break_cup:    { name: '突破', cmd: '突破', req: 4, targets: 1, ends: true, help: '砸杯跳轮，额外摸一张牌' },
  blessing:     { name: '恶魔的祝福', cmd: '祝福', req: 6, targets: 1, help: '单杯度数翻倍，可叠至 ×16，也能放大负数' },
  heaven_hell:  { name: '天堂地狱', cmd: '天狱', req: 7, targets: 1, help: '等概率改成气泡水或地狱生命之水，重置倍率并盖回去' },
  chaos_bell:   { name: '混乱之铃', cmd: '混乱', req: 9, targets: 0, ends: true, full: true, help: '满桌时随机连饮两杯，75% 对手喝，25% 自己喝' },
  pukey_kiss:   { name: '呕吐之吻', cmd: '吻', req: 12, targets: 1, ends: true, help: '把一杯转给对手，气泡水也算' },
};

const TWISTS = {
  double:        { name: '双倍狂欢', help: '所有杯子度数翻倍，单杯限 ±99' },
  chaser:        { name: '解酒水吧', help: '每轮必有一杯气泡水' },
  hellfire:      { name: '地狱烈焰', help: '每轮必有地狱生命之水' },
  sudden_death:  { name: '绝命烈酒', help: '只发基础度数至少 +6 的酒' },
  armageddon:    { name: '天堂与末日', help: '仅气泡水与地狱生命之水，各至少一杯' },
  brain_fog:     { name: '酒精脑雾', help: '所有手牌门槛 +5' },
  chaos_shuffle: { name: '混沌洗牌', help: '降临时双方等量重洗手牌' },
  final_call:    { name: '终杯宣告', help: '超醉才出局，普通爆表退回上限减 4' },
  booze_curse:   { name: '酒鬼诅咒', help: '正常轮喝得少的一方酒量上限 -3' },
};

const DIFFICULTIES = {
  微醺: { maxDrunk: 20, chips: 1, startHandCount: 0, winExp: 10 },
  狂饮: { maxDrunk: 26, chips: 2, startHandCount: 1, winExp: 15 },
  地狱: { maxDrunk: 32, chips: 3, startHandCount: 2, winExp: 25 },
};
const CARD_KEYS = Object.keys(CARDS);
const CARD_COMMANDS = new Map(Object.entries(CARDS).flatMap(([id, card]) => [[card.cmd, id], [card.name, id]]));
const TWIST_KEYS = Object.keys(TWISTS);

function shuffle(values) {
  for (let i = values.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [values[i], values[j]] = [values[j], values[i]];
  }
  return values;
}

function newCup(code) {
  return { code, baseDeg: DRINKS[code].baseDeg, mult: 1, revealed: false, used: false, broken: false, transformed: false };
}

function weightedDrink(candidates, round) {
  const weight = (code) => code === 'hell_spirit' && round >= 3 ? 14 : DRINKS[code].weight;
  let point = Math.random() * candidates.reduce((total, code) => total + weight(code), 0);
  return candidates.find((code) => (point -= weight(code)) < 0) ?? candidates.at(-1);
}

function dealCups(match) {
  const twist = match.activeTwist;
  const codes = [];
  if (twist === 'chaser' || twist === 'armageddon') codes.push('water');
  if (twist === 'hellfire' || twist === 'armageddon') codes.push('hell_spirit');
  if (twist === 'armageddon') {
    codes.push(pick(['water', 'hell_spirit']));
  } else {
    while (codes.length < 3) {
      const candidates = Object.keys(DRINKS).filter((code) =>
        (twist !== 'sudden_death' || DRINKS[code].baseDeg >= 6) && !(code === 'water' && codes.includes(code)));
      codes.push(weightedDrink(candidates, match.round));
    }
  }
  match.cups = shuffle(codes).map(newCup);
}

function effectiveDeg(match, cup) {
  return clamp(cup.baseDeg * cup.mult * (match.activeTwist === 'double' ? 2 : 1), -99, 99);
}

function effectiveReq(match, code) {
  return CARDS[code].req + (match.activeTwist === 'brain_fog' ? 5 : 0);
}

function cardPoolFor(match, player) {
  if (player?.bot && match.difficulty !== '地狱') {
    return CARD_KEYS.filter((code) => !CARDS[code].full);
  }
  return CARD_KEYS;
}

function drawCards(match, player, count = 1) {
  const pool = cardPoolFor(match, player);
  for (let i = 0; i < count && player.hand.length < match.maxHandSize; i++) player.hand.push(pick(pool));
}

function changeTwist(match, lines) {
  match.activeTwist = pick(TWIST_KEYS.filter((code) => code !== match.activeTwist));
  const twist = TWISTS[match.activeTwist];
  if (match.activeTwist === 'chaos_shuffle') {
    for (const p of match.players) {
      const pool = cardPoolFor(match, p);
      p.hand = p.hand.map(() => pick(pool));
    }
  }
  lines.push(`酒馆异变「${twist.name}」${twist.help}`);
}

function beginRound(match, lines) {
  if (match.round > 0) {
    for (const p of match.players) drawCards(match, p);
    if (match.mode === 'pvp' || (match.mode === 'pve' && match.difficulty === '地狱')) {
      match.firstIdx = 1 - match.firstIdx;
    }
  }
  match.round++;
  match.turnIdx = match.firstIdx;
  match.roundDegrees = [0, 0];
  match.rerolls = 0;
  match.cupsLocked = false;
  match.twistChanged = false;
  if ((match.round === 1 && match.difficulty === '地狱') || (match.round > 1 && (match.round - 1) % 3 === 0)) {
    changeTwist(match, lines);
  }
  dealCups(match);
  if (match.mode === 'pve' && match.difficulty === '地狱' && match.firstIdx === 1) {
    lines.push(`🔥 第 ${match.round} 轮由 [${match.players[1].name}] 夺得先手！`);
  }
}

function advanceRound(store, match, lines) {
  beginRound(match, lines);
  if (match.mode === 'pve' && match.turnIdx === 1) {
    return botTurn(store, match, lines);
  }
  return null;
}

function startGame(store, match, config, lines) {
  const pve = match.mode === 'pve';
  const levels = match.players.map((p) => p.bot ? 1 : levelOf(store.profiles[p.key]?.exp));
  const avg = Math.floor((levels[0] + levels[1]) / 2);
  match.status = 'playing';
  match.round = 0;
  match.firstIdx = 0;
  match.clutchPlayers = [];
  match.activeTwist = '';
  match.maxHandSize = config.maxHandSize;
  match.overkillStakeMultiplier = Number(config.overkillStakeMultiplier);
  match.players.forEach((p, i) => {
    const lv = levels[i];
    const applied = pve || config.pvpLevelMode === 'individual' ? lv : config.pvpLevelMode === 'avg_scale' ? avg : 1;
    const bonus = calcLevelBonus(applied);
    const extra = !pve && config.pvpLevelMode === 'individual'
      ? clamp(Math.floor((levels[1 - i] - lv) / 3), 0, 2) : 0;
    const bot = p.bot ? DIFFICULTIES[match.difficulty] : null;
    p.lv = lv;
    p.maxDrunk = bot?.maxDrunk ?? (config.baseMaxDrunk + bonus.maxDrunkBonus);
    p.chips = bot?.chips ?? (config.baseChips + bonus.chipsBonus + extra);
    p.drunk = 0;
    p.hand = [];
    drawCards(match, p, bot?.startHandCount ?? bonus.startHandCount);
    if (!p.bot) {
      const profile = getProfile(store, p);
      profile.lv = lv;
      if (!pve || match.scoreMode === 'luck') {
        const counts = store.daily[match.mode];
        counts[p.key] = (counts[p.key] || 0) + 1;
      }
    }
  });
  beginRound(match, lines);
}

const available = (cup) => cup && !cup.used && !cup.broken;
const fullTable = (match) => match.cups.length === 3 && match.cups.every(available);

// 判负优先于自动喝下一杯、补牌和切换先手。返回输家下标，未出局返回 null。
function checkOut(match, idx, lines) {
  const player = match.players[idx];
  if (player.drunk < player.maxDrunk) return null;
  if (match.activeTwist === 'final_call' && player.drunk < player.maxDrunk + 10) {
    player.drunk = Math.max(0, player.maxDrunk - 4);
    const survivors = match.clutchPlayers ??= [];
    if (!player.bot && !survivors.includes(idx)) survivors.push(idx);
    lines.push(`${player.name} 硬撑没吐！醉度退回 ${player.drunk}`);
    return null;
  }
  return idx;
}

function drink(store, match, idx, pos, lines) {
  const player = match.players[idx];
  const cup = match.cups[pos];
  const degree = effectiveDeg(match, cup);
  cup.used = cup.revealed = true;
  cup.drunkBy = idx;
  match.roundDegrees[idx] += degree;
  player.drunk = Math.max(0, player.drunk + degree);
  lines.push(`${player.name} 喝下 ${pos + 1} 号${DRINKS[cup.code].name}（${signed(degree)}），醉度 ${player.drunk}/${player.maxDrunk}`);
  addExp(store, player, degree, lines);
  const out = checkOut(match, idx, lines);
  if (degree >= 18 && out === null) unlockBadge(store, match, idx, 'iron_stomach');
  return out;
}

function endNormalRound(store, match, lines) {
  const [a, b] = match.roundDegrees;
  if (match.activeTwist === 'booze_curse' && a !== b) {
    const idx = a < b ? 0 : 1;
    const player = match.players[idx];
    player.maxDrunk = Math.max(8, player.maxDrunk - 3);
    lines.push(`酒鬼诅咒！${player.name} 的酒量上限降至 ${player.maxDrunk}`);
    if (checkOut(match, idx, lines) !== null) return idx;
  }
  return advanceRound(store, match, lines);
}

function reroll(match, player, rule, lines) {
  if (rule) {
    if (match.twistChanged) return '本轮已经换过场规了';
    if (player.chips < 1) return '换规需要 1 枚筹码';
    player.chips--;
    match.twistChanged = true;
    changeTwist(match, lines);
    // 已饮或被操作过的桌面不能借换规重发。生成类场规从下次发杯开始生效。
    if (fullTable(match) && !match.cupsLocked) dealCups(match);
    else if (['chaser', 'hellfire', 'sudden_death', 'armageddon'].includes(match.activeTwist)) {
      lines.push('保留已操作的杯子，新酒单从下次发杯生效');
    }
    return '';
  }
  if (!fullTable(match)) return '后手不能换酒，桌面已有人喝过';
  if (match.cupsLocked) return '本轮酒杯已锁定，不能再换酒';
  const cost = match.rerolls === 0 ? 0 : 1;
  if (player.chips < cost) return '筹码不足，本轮再次换酒需要 1 枚';
  player.chips -= cost;
  match.rerolls++;
  dealCups(match);
  lines.push(cost ? `换酒花掉 1 枚筹码，还剩 ${player.chips} 枚` : '本轮首次换酒免费');
  return '';
}

function cardError(match, player, code, positions) {
  const card = CARDS[code];
  if (!player.hand.includes(code)) return `手里没有「${card.name}」`;
  const req = effectiveReq(match, code);
  if (player.drunk < req) return `「${card.name}」需要醉度 ≥ ${req}，你现在是 ${player.drunk}`;
  if (card.full && !fullTable(match)) return `「${card.name}」只能在满 3 杯时使用`;
  if (positions.length !== card.targets || positions.some((i) => !Number.isInteger(i) || i < 0 || i > 2)) {
    return `用法「${cardUsage(card)}」，杯号只能选 1~3`;
  }
  if (new Set(positions).size !== positions.length) return '双饮要选两个不同的杯子';
  if (positions.some((i) => !available(match.cups[i]))) return '这杯已经喝掉或砸碎了';
  if (code === 'check' && match.cups[positions[0]].revealed) return '这杯已经翻开，不消耗查验牌';
  return '';
}

// 玩家和老板娘共用同一个效果执行器。校验通过才扣牌，终结牌不走普通轮次诅咒。
function playCard(store, match, code, positions, lines) {
  const idx = match.turnIdx;
  const player = match.players[idx];
  const other = 1 - idx;
  const card = CARDS[code];
  const [a, b] = positions;
  const cup = match.cups[a];
  player.hand.splice(player.hand.indexOf(code), 1);
  if (card.targets && !card.ends) match.cupsLocked = true;
  lines.push(`${player.name} 打出「${card.name}」`);
  switch (code) {
    case 'check':
      cup.revealed = true;
      lines.push(`${a + 1} 号是${DRINKS[cup.code].name}（${signed(effectiveDeg(match, cup))}）`);
      break;
    case 'sober':
      player.drunk = Math.max(0, player.drunk - 6);
      player.maxDrunk = Math.max(8, player.maxDrunk - 2);
      lines.push(`醉度降至 ${player.drunk}，本局酒量上限变为 ${player.maxDrunk}`);
      break;
    case 'blessing':
      cup.mult = Math.min(16, cup.mult * 2);
      lines.push(`${a + 1} 号杯倍率 ×${cup.mult}`);
      break;
    case 'heaven_hell':
      match.cups[a] = { ...newCup(Math.random() < 0.5 ? 'water' : 'hell_spirit'), transformed: true };
      lines.push(`${a + 1} 号杯已改造，倍率归一，重新盖回暗杯`);
      break;
    case 'break_cup':
      cup.broken = true;
      drawCards(match, player);
      lines.push(`砸碎 ${a + 1} 号杯，跳过本轮，额外摸一张牌`);
      break;
    case 'double_drink': {
      const last = 3 - a - b;
      return drink(store, match, idx, a, lines)
        ?? drink(store, match, idx, b, lines)
        ?? drink(store, match, other, last, lines);
    }
    case 'chaos_bell': {
      const target = Math.random() < 0.75 ? other : idx;
      const [first, second] = shuffle([0, 1, 2]);
      lines.push(target === idx ? '铃声反噬，自己连饮！' : '铃声命中，对方连饮！');
      return drink(store, match, target, first, lines) ?? drink(store, match, target, second, lines);
    }
    case 'pukey_kiss':
      if (effectiveDeg(match, cup) < 0) unlockBadge(store, match, idx, 'sweet_kiss');
      return drink(store, match, other, a, lines);
  }
  return null;
}

// 暗杯没有 code、baseDeg 或有效度数。成分池独立排序，不能从顺序推断杯号。
function publicTable(match) {
  const pool = match.cups.map((cup) => cup.code).sort((a, b) => DRINKS[a].baseDeg - DRINKS[b].baseDeg);
  const cups = match.cups.map((cup, pos) => {
    const { used, broken, revealed, mult, transformed } = cup;
    const view = { pos, used, broken, revealed, mult, transformed };
    if (revealed) Object.assign(view, { code: cup.code, name: DRINKS[cup.code].name, degree: effectiveDeg(match, cup) });
    return view;
  });
  return { pool, cups };
}

// 只传公开局面。明杯逐个从多重集扣除，暗杯按各自倍率先算封顶度数再取期望。
function planBot({ pool, cups, activeTwist, difficulty, self, rival }, allowCard) {
  const remaining = [...pool];
  for (const cup of cups) {
    if (cup.revealed) remaining.splice(remaining.indexOf(cup.code), 1);
  }
  const options = cups.filter(available).map((cup) => {
    const value = cup.revealed ? cup.degree : remaining.reduce((sum, code) =>
      sum + effectiveDeg({ activeTwist }, { baseDeg: DRINKS[code].baseDeg, mult: cup.mult }), 0) / remaining.length;
    return { ...cup, value };
  });
  const can = (id) => allowCard && self.hand.includes(id) && self.drunk >= effectiveReq({ activeTwist }, id);
  const cast = (code, cup) => ({ code, positions: cup ? [cup.pos] : [] });
  const margin = self.maxDrunk + (activeTwist === 'final_call' ? 10 : 0) - self.drunk;
  const hidden = options.filter((o) => !o.revealed);
  if (difficulty === '微醺') {
    if (hidden.length && can('check') && Math.random() < 0.08) return cast('check', pick(hidden));
    const safe = options.filter((o) => !o.revealed || o.value < margin);
    return { pos: pick(safe.length ? safe : options).pos };
  }

  const ordered = shuffle(options).sort((a, b) => a.value - b.value);
  const low = ordered[0];
  const high = ordered.at(-1);
  if (difficulty === '地狱') {
    const kill = rival.drunk + high.value >= rival.maxDrunk + (activeTwist === 'final_call' ? 10 : 0);
    if (can('pukey_kiss') && high.value > 0 && (kill || high.value >= 6 || margin <= 6)) return cast('pukey_kiss', high);
    if (options.length === 3 && can('chaos_bell') && margin > 6) return cast('chaos_bell');
    // 偶数轮先手刚发杯时必为全暗桌，沿用公开成分池的期望值和安全余量。
    if (options.length === 3 && can('double_drink') && (high.revealed || hidden.length === 3)
        && high.value >= 6 && ordered[0].value + ordered[1].value < margin) {
      return { code: 'double_drink', positions: [ordered[0].pos, ordered[1].pos] };
    }
  }
  if (margin <= 8 && can('sober')) return cast('sober');
  if (low.revealed && low.value < 0 && low.mult < 16 && can('blessing')) return cast('blessing', low);
  if (low.value >= margin && can('break_cup')) return cast('break_cup', high);
  if (hidden.length && can('check')) return cast('check', pick(hidden));
  if (difficulty === '地狱' && high.value > 0 && can('pukey_kiss')) return cast('pukey_kiss', high);
  if (low.revealed && low.value >= 6 && can('heaven_hell')) return cast('heaven_hell', low);
  return { pos: low.pos };
}

function botTurn(store, match, lines) {
  const [rival, self] = match.players;
  const plan = (allowCard) => planBot({
    ...publicTable(match), difficulty: match.difficulty, activeTwist: match.activeTwist, self, rival,
  }, allowCard);
  let action = plan(true);
  if (action.code && !cardError(match, self, action.code, action.positions)) {
    const out = playCard(store, match, action.code, action.positions, lines);
    if (out !== null) return out;
    if (CARDS[action.code].ends) {
      return advanceRound(store, match, lines);
    }
    action = plan(false);
  }
  const out = drink(store, match, 1, action.pos, lines);
  if (out !== null) return out;
  if (match.turnIdx !== match.firstIdx) return endNormalRound(store, match, lines);
  match.turnIdx = 0;
  return null;
}

function normalDrink(store, match, pos, lines) {
  const out = drink(store, match, match.turnIdx, pos, lines);
  if (out !== null) return out;
  if (match.turnIdx !== match.firstIdx) return endNormalRound(store, match, lines);
  match.turnIdx = 1 - match.firstIdx;
  if (match.mode === 'pve') return botTurn(store, match, lines);
  return null;
}

// 今日人品与本群独立酒馆积分采用同一组转移边界。单人局只改人类玩家。
const stakeUnit = (match) => match.scoreMode === 'luck' ? '人品' : '酒馆积分';
const settlementKey = (match) => `booze:${match.id}`;

function transferScores(before, winnerIdx, stake, maxScore) {
  const loserIdx = 1 - winnerIdx;
  const wBefore = before[winnerIdx];
  const lBefore = before[loserIdx];
  const actualLost = lBefore == null ? stake : Math.min(stake, Math.max(0, lBefore - MIN_LUCK_SCORE));
  const actualGain = wBefore == null ? 0 : Math.min(actualLost, maxScore - wBefore);
  const comebackBonus = wBefore != null && actualLost > 0 && wBefore + actualGain < 0
    ? Math.min(DEBT_COMEBACK_BONUS, -(wBefore + actualGain)) : 0;
  const wAfter = wBefore == null ? null : wBefore + actualGain + comebackBonus;
  const lAfter = lBefore == null ? null : lBefore - actualLost;
  return {
    wBefore, wAfter, lBefore, lAfter, actualLost, actualGain, comebackBonus,
    enteredDebt: lBefore != null && lBefore >= 0 && lAfter < 0,
    deepenedDebt: lBefore != null && lBefore < 0 && lAfter < lBefore,
    clearedDebt: wBefore != null && wBefore < 0 && wAfter >= 0,
  };
}

function transferStandalone(store, sessionKey, match, verdict) {
  const stats = match.players.map((p) => p.bot ? null : statsFor(store, sessionKey, p));
  const scores = transferScores(stats.map((s) => s?.points), verdict.winnerIdx, verdict.effectiveStake, MAX_STANDALONE_POINTS);
  stats.forEach((s, i) => {
    if (s) s.points = i === verdict.winnerIdx ? scores.wAfter : scores.lAfter;
  });
  return { applied: true, mode: 'standalone', ...scores };
}

function findCommittedLuckSettlement(match, luck) {
  if (match.scoreMode !== 'luck' || !match.id) return null;
  const data = luck === undefined ? readJsonSafe(LUCK_STORE_FILE) : luck;
  if (data?.date !== match.luckDate) return null;
  return data?.settledDuels?.[settlementKey(match)] ?? null;
}

function transferLuckPoints(sessionKey, match, verdict) {
  // 回执与分数在同一次原子替换中提交。跨插件读改写之间不要插入 await。
  const { data: luck } = readJsonStrict(LUCK_STORE_FILE);
  const committed = findCommittedLuckSettlement(match, luck);
  if (committed) return committed;
  if (match.luckDate !== getBeijingDateKey() || luck?.date !== match.luckDate) {
    return { applied: false, reason: '已跨北京时间零点或今日人品已刷新，不扣新一天的人品分' };
  }
  if (!isDailyLuckInstalled({ bypassCache: true })) {
    return { applied: false, reason: '今日人品已停用，本局不扣分' };
  }
  const accounts = match.players.map((p) => {
    if (p.bot) return null;
    const key = resolveEffectiveLuckKey(sessionKey, p.id, luck, match, p.luckKey);
    // 今日人品重抽时可能把旧微信条目并到已绑定的 QQ。只认可开局锁定过的两个键。
    if (p.luckKey && key !== p.luckKey && key !== p.key) return null;
    return luck.users?.[key];
  });
  if (match.players.some((p, i) => !p.bot && !Number.isFinite(accounts[i]?.score))) {
    return { applied: false, reason: '开局的人品账户已变动或记录不完整，本局不扣分' };
  }
  if (accounts[0] === accounts[1]) return { applied: false, reason: '同一人品账户不转分' };
  const scores = transferScores(accounts.map((a) => a?.score), verdict.winnerIdx, verdict.effectiveStake, MAX_LUCK_SCORE);
  luck.groups ??= {};
  const grp = luck.groups[sessionKey] ??= { entries: {}, kingId: '', kingScore: -9999 };
  const prevKing = grp.kingId;
  grp.entries ??= {};
  accounts.forEach((account, i) => {
    if (!account) return;
    const player = match.players[i];
    const after = i === verdict.winnerIdx ? scores.wAfter : scores.lAfter;
    if (!Number.isFinite(account.baseScore)) account.baseScore = account.score;
    account.duelDelta = (Number(account.duelDelta) || 0) + after - account.score;
    account.score = after;
    account.tier = getTierLabel(after);
    const entry = grp.entries[player.id] ??= { id: player.id, joinedAt: Date.now() };
    entry.score = after;
    entry.name = player.name;
  });
  recalcLuckKing(grp);
  const kingNotice = grp.kingId && grp.kingId !== prevKing
    ? `👑 新运气王 [${safeName(grp.entries[grp.kingId]?.name)}]（${grp.kingScore}）` : '';
  const receipt = { applied: true, mode: 'luck', verdict, ...scores, kingNotice };
  luck.settledDuels ??= {};
  if (typeof luck.settledDuels !== 'object' || Array.isArray(luck.settledDuels)) throw new Error('人品回执格式无效');
  luck.settledDuels[settlementKey(match)] = receipt;
  luck.updatedAt = Date.now();
  writeJsonAtomic(LUCK_STORE_FILE, luck);
  return receipt;
}

function history(reply, historySummary) {
  return { block: true, reply, recordToHistory: true, recordUserMessage: false, historySummary };
}

function finishMatch(store, sessionKey, match, loserIdx, lines, reason, timeoutHalf = false) {
  const winnerIdx = 1 - loserIdx;
  const loser = match.players[loserIdx];
  const overkill = !timeoutHalf && loser.drunk >= loser.maxDrunk + 10;
  let effectiveStake = match.stake;
  if (timeoutHalf && effectiveStake > 0) effectiveStake = Math.max(1, Math.floor(effectiveStake / 2));
  else if (overkill) effectiveStake = Math.round(effectiveStake * match.overkillStakeMultiplier);
  match.pendingVerdict = {
    winnerIdx, winnerId: match.players[winnerIdx].id, loserId: loser.id, effectiveStake,
    timeoutHalf, overkill, reasonLine: reason,
  };
  match.status = 'settling';
  // 此次落盘包含终局动作和饮酒经验。成功之前不能碰另一个插件的余额。
  saveStore(store);
  return finalizePendingVerdict(store, sessionKey, match, lines);
}

function finalizePendingVerdict(store, sessionKey, match, lines = [], committed = findCommittedLuckSettlement(match)) {
  const verdict = committed?.verdict ?? match.pendingVerdict;
  if (!verdict) throw new Error('缺少结算裁决');
  const winnerIdx = verdict.winnerId ? match.players.findIndex((p) => p.id === verdict.winnerId) : verdict.winnerIdx;
  if (winnerIdx !== 0 && winnerIdx !== 1) throw new Error('结算选手不匹配');
  const winner = match.players[winnerIdx];
  const loser = match.players[1 - winnerIdx];
  if (verdict.loserId && verdict.loserId !== loser.id) throw new Error('结算对手不匹配');
  const resolved = { ...verdict, winnerIdx, effectiveStake: verdict.effectiveStake ?? match.stake };
  const overkill = !resolved.timeoutHalf && (resolved.overkill ?? (loser.drunk >= loser.maxDrunk + 10));
  const title = overkill ? '🔥 超醉绝杀（OVERKILL）' : '酒局落幕';
  lines.push(`${title} · ${resolved.reasonLine || '恢复先前裁决'}，${winner.name} 获胜！`);

  if (resolved.effectiveStake > 0) {
    const receipt = committed ?? (match.scoreMode === 'luck'
      ? transferLuckPoints(sessionKey, match, resolved)
      : transferStandalone(store, sessionKey, match, resolved));
    if (receipt.applied) {
      const deltas = [];
      if (!winner.bot) deltas.push(`${winner.name} ${receipt.wBefore} → ${receipt.wAfter}`);
      if (!loser.bot) deltas.push(`${loser.name} ${receipt.lBefore} → ${receipt.lAfter}`);
      const tag = resolved.timeoutHalf ? '超时折半' : overkill ? '超醉' : '';
      lines.push(`${tag}结算 ${resolved.effectiveStake} ${stakeUnit(match)} · ${deltas.join('，')}`);
      if (receipt.comebackBonus) lines.push(`负债翻盘，额外回血 +${receipt.comebackBonus}`);
      if (receipt.kingNotice) lines.push(receipt.kingNotice);
    } else if (receipt.reason) lines.push(receipt.reason);
  }

  for (const player of match.players) {
    if (player.bot) continue;
    const stats = statsFor(store, sessionKey, player);
    const profile = getProfile(store, player);
    const field = player === winner ? 'wins' : 'losses';
    stats[field] = (stats[field] || 0) + 1;
    profile[field] = (profile[field] || 0) + 1;
    if (player === winner) {
      const bonus = (DIFFICULTIES[match.difficulty]?.winExp ?? 10) + (overkill ? 15 : 0);
      if (overkill) stats.overkills = (stats.overkills || 0) + 1;
      lines.push(`${player.name} 胜利经验 +${bonus}${overkill ? '（含超醉 +15）' : ''}`);
      addExp(store, player, bonus, lines);
      // 以最终裁决为准，胜局记录和胜场、奖励同一次写盘。
      if (match.mode === 'pve' && match.difficulty === '地狱' && !resolved.timeoutHalf) {
        unlockBadge(store, match, winnerIdx, 'hell_slayer');
      }
      if (overkill) unlockBadge(store, match, winnerIdx, 'overkill_master');
      if (match.clutchPlayers?.includes(winnerIdx)) unlockBadge(store, match, winnerIdx, 'clutch_survivor');
    }
  }
  appendBadgeNotices(match, lines);
  // 战绩、胜利奖励、独立积分与移除活跃局一次提交。写失败时仍能从原裁决重放。
  removeMatch(store, sessionKey);
  const summary = `酒鬼酒诡 · ${winner.name} 战胜 ${loser.name}（${title}）`;
  return history(lines.join('\n'), summary);
}

function extractQqGroupId(sessionKey) {
  const m = /^(?:qq:)?group:(\d+)$/i.exec(String(sessionKey || '').trim());
  return m ? m[1] : '';
}

function extractQqPrivateId(sessionKey) {
  const m = /^(?:qq:)?private:(\d+)$/i.exec(String(sessionKey || '').trim());
  return m ? m[1] : '';
}

function readOneBotHttpConfig() {
  const cfg = readJsonSafe(BRIDGE_CONFIG_FILE);
  const ob = cfg?.onebot;
  const httpUrl = String(ob?.httpUrl || '').trim().replace(/\/+$/, '');
  const token = String(ob?.httpAccessToken || ob?.accessToken || '').trim();
  return { httpUrl, token };
}

function isAllowedOneBotHttpUrl(rawUrl, { allowLanHttp = false } = {}) {
  let u;
  try {
    u = new URL(rawUrl);
  } catch {
    return false;
  }
  if (u.username || u.password || u.search || u.hash) return false;
  if (u.protocol === 'https:') return true;
  if (u.protocol !== 'http:') return false;
  const host = String(u.hostname || '').toLowerCase().replace(/^\[|\]$/g, '');
  if (!host) return false;
  if (host === 'localhost' || host === '::1' || host === '0:0:0:0:0:0:0:1') return true;
  const m = host.match(/^(\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})$/);
  if (!m) return false;
  const [a, b, c, d] = m.slice(1).map(Number);
  if ([a, b, c, d].some((n) => n < 0 || n > 255)) return false;
  if (a === 127) return true;
  if (!allowLanHttp) return false;
  if (a === 10) return true;
  if (a === 172 && b >= 16 && b <= 31) return true;
  if (a === 192 && b === 168) return true;
  return false;
}

function liveSettings() {
  return readJsonSafe(path.join(DATA_STATE_DIR, 'extensions-config.json'))?.configs?.[EXTENSION_META.id] ?? {};
}

function canSend(sessionKey, allowLanHttp) {
  if (!extractQqGroupId(sessionKey) && !extractQqPrivateId(sessionKey)) return false;
  const { httpUrl } = readOneBotHttpConfig();
  return Boolean(httpUrl && isAllowedOneBotHttpUrl(httpUrl, { allowLanHttp }));
}

async function postOneBotGroupMessage(sessionKey, message, allowLanHttp, timeoutMs = 6000) {
  const groupId = extractQqGroupId(sessionKey);
  const privateId = groupId ? '' : extractQqPrivateId(sessionKey);
  const { httpUrl, token } = readOneBotHttpConfig();
  // 后台任务实际发送前重新确认，不能沿用开局时的内网放行状态。
  const allowed = allowLanHttp === true && liveSettings().allowLanHttpOneBot === true;
  if ((!groupId && !privateId) || !httpUrl || !isAllowedOneBotHttpUrl(httpUrl, { allowLanHttp: allowed })) {
    throw new Error('OneBot 推送地址不可用');
  }
  const headers = { 'content-type': 'application/json' };
  if (token) headers.authorization = `Bearer ${token}`;
  const endpoint = groupId ? `${httpUrl}/send_group_msg` : `${httpUrl}/send_private_msg`;
  const payload = groupId
    ? { group_id: Number(groupId), message }
    : { user_id: Number(privateId), message };
  const resp = await fetch(endpoint, {
    method: 'POST', headers, redirect: 'error', signal: AbortSignal.timeout(timeoutMs),
    body: JSON.stringify(payload),
  });
  if (!resp.ok) throw new Error('OneBot 请求失败');
  const data = await resp.json();
  if (!data || (data.status !== 'ok' && data.retcode == null)
      || (data.status && data.status !== 'ok') || Number(data.retcode ?? 0) !== 0) {
    throw new Error('OneBot 消息未送达');
  }
}

function clearMatchTimer(sessionKey) {
  clearTimeout(activeTimers.get(sessionKey));
  activeTimers.delete(sessionKey);
}

function removeMatch(store, sessionKey) {
  delete store.active[sessionKey];
  saveStore(store);
  clearMatchTimer(sessionKey);
  queued.delete(sessionKey);
}

function deadline(match) {
  const duration = match.status === 'waiting' ? CHALLENGE_TIMEOUT_MS : match.turnTimeoutMs;
  return match.updatedAt + duration;
}

function pending(match, receipt) {
  return match.status === 'settling' || match.pendingVerdict || receipt;
}

function cleanupStaleMatch(store, sessionKey, match) {
  const committed = findCommittedLuckSettlement(match);
  if (pending(match, committed)) return finalizePendingVerdict(store, sessionKey, match, [], committed);
  if (Date.now() < deadline(match)) return null;
  if (match.status === 'waiting') {
    removeMatch(store, sessionKey);
    return { block: true, reply: '拼酒邀请超过 60 秒无人接战，已自动取消' };
  }
  const loser = match.players[match.turnIdx];
  return finishMatch(store, sessionKey, match, match.turnIdx, [],
    `${loser.name} 超过 ${match.turnTimeoutMs / 1000} 秒未行动，超时醉倒认输`, true);
}

function scheduleMatchTimer(sessionKey, snapshot, log, retry = false) {
  clearMatchTimer(sessionKey);
  const wait = retry ? 15_000 : Math.max(0, deadline(snapshot) - Date.now());
  const timer = setTimeout(() => {
    if (activeTimers.get(sessionKey) !== timer) return;
    activeTimers.delete(sessionKey);
    try {
      const store = loadStore();
      const cur = store.active[sessionKey];
      if (!cur || cur.id !== snapshot.id) return;
      const result = cleanupStaleMatch(store, sessionKey, cur);
      if (!result) {
        scheduleMatchTimer(sessionKey, cur, log);
        return;
      }
      const lan = liveSettings().allowLanHttpOneBot === true;
      if (result.reply && canSend(sessionKey, lan)) {
        const msg = [{ type: 'text', data: { text: result.reply } }];
        void postOneBotGroupMessage(sessionKey, msg, lan).catch(() => log?.('[booze-trick] 超时播报未送达'));
      }
    } catch {
      log?.('[booze-trick] 结算暂不可用，稍后重试');
      scheduleMatchTimer(sessionKey, snapshot, log, true);
    }
  }, wait);
  timer.unref?.();
  activeTimers.set(sessionKey, timer);
}

function persistTurn(store, sessionKey, match, config, log) {
  match.updatedAt = Date.now();
  match.revision = (match.revision || 0) + 1;
  match.turnTimeoutMs = config.turnTimeoutSec * 1000;
  store.active[sessionKey] = match;
  saveStore(store);
  scheduleMatchTimer(sessionKey, match, log);
}

// 逐群重读并提交，失败局的内存改动不会被下一局带回磁盘。
function recoverActive(clear, log) {
  const counts = { cleared: 0, finalized: 0, failed: 0 };
  // 仅用快照排序。先补有裁决或回执的局，真正处理时仍逐群读取最新存档。
  const active = Object.entries(loadStore().active);
  const luck = active.some(([, m]) => m?.scoreMode === 'luck') ? readJsonSafe(LUCK_STORE_FILE) : null;
  const decided = [], others = [];
  for (const [key, m] of active) {
    if (m && pending(m, findCommittedLuckSettlement(m, luck))) decided.push(key);
    else others.push(key);
  }
  for (const sessionKey of [...decided, ...others]) {
    let match;
    try {
      const store = loadStore();
      match = store.active[sessionKey];
      if (!match) continue;
      const committed = findCommittedLuckSettlement(match);
      if (pending(match, committed)) {
        finalizePendingVerdict(store, sessionKey, match, [], committed);
        counts.finalized++;
      } else if (clear) {
        removeMatch(store, sessionKey);
        counts.cleared++;
      } else {
        scheduleMatchTimer(sessionKey, match, log);
      }
    } catch {
      counts.failed++;
      if (match) scheduleMatchTimer(sessionKey, match, log, true);
    }
  }
  return counts;
}

function restoreActiveTimers(log) {
  return recoverActive(false, log);
}

function describeMode(match) {
  const mode = match.mode === 'pve' ? `PvE · ${match.difficulty}` : 'PvP';
  return match.stake > 0 ? `${mode} · 押 ${match.stake} ${stakeUnit(match)}` : mode;
}

function formatCupChoices(availPositions) {
  if (availPositions.length === 3) return '喝 1~3';
  if (availPositions.length === 2 && availPositions[1] - availPositions[0] === 1) {
    return `喝 ${availPositions[0]}~${availPositions[1]}`;
  }
  return `喝 ${availPositions.join('、')}`;
}

function battleView(match) {
  const { cups, pool } = publicTable(match);
  const current = match.players[match.turnIdx];
  const canReroll = fullTable(match) && !match.cupsLocked && (!match.rerolls || current.chips > 0);
  const playable = current.hand.some((code) => current.drunk >= effectiveReq(match, code)
    && (!CARDS[code].full || fullTable(match)) && (code !== 'check' || cups.some((c) => available(c) && !c.revealed)));
  const availPositions = cups.filter(available).map((c) => c.pos + 1);
  const moves = [canReroll && '换酒', !match.twistChanged && current.chips > 0 && '换规',
    playable && '出牌', formatCupChoices(availPositions)].filter(Boolean);
  return {
    round: match.round, modeLabel: describeMode(match), firstIdx: match.firstIdx, turnIdx: match.turnIdx,
    twist: TWISTS[match.activeTwist] || null, untilTwist: 3 - (match.round - 1) % 3,
    players: match.players.map((p) => ({
      name: p.name, lv: p.lv, title: p.bot ? '酒馆老板娘' : titleOf(p.lv),
      drunk: p.drunk, maxDrunk: p.maxDrunk, chips: p.chips,
      hand: p.hand.map((code) => ({ name: CARDS[code].cmd, req: effectiveReq(match, code) })),
    })),
    cups, pool: pool.map((code) => `${DRINKS[code].name}(${signed(DRINKS[code].baseDeg)})`),
    hint: `轮到 [${current.name}]  ｜  ${moves.join('  ·  ')}`,
  };
}

function formatStatusPanel(view) {
  const twist = view.twist ? `${view.twist.name} · ${view.twist.help}` : `常规酒局 · 距异变还差 ${view.untilTwist} 轮`;
  const lines = [`酒鬼酒诡 · 第 ${view.round} 轮 · ${view.modeLabel}`, twist];
  for (const [idx, p] of view.players.entries()) {
    const hand = p.hand.map((c) => `${c.name}(${c.req})`).join(' ') || '无牌';
    const first = idx === view.firstIdx ? ' [先]' : '';
    lines.push(`[${p.name}]${first} LV.${p.lv} ${p.title} · ${p.drunk}/${p.maxDrunk} · 筹×${p.chips} · ${hand}`);
  }
  lines.push(view.cups.map((c) => {
    const label = c.used ? '已饮' : c.broken ? '已碎' : c.revealed ? `${c.name}(${signed(c.degree)})` : '?';
    return `${c.pos + 1}号 ${label}${c.mult > 1 ? ' ×' + c.mult : ''}${c.transformed ? ' 天狱' : ''}`;
  }).join('  '));
  lines.push(`本轮成分池（基础）· ${view.pool.join(' / ')}`, view.hint);
  return lines.join('\n');
}

function renderBattleCardBase64(view, timeoutMs) {
  return new Promise((resolve, reject) => {
    const python = process.platform === 'win32' ? 'python' : 'python3';
    const child = spawn(python, [RENDER_SCRIPT], {
      windowsHide: true, stdio: ['pipe', 'pipe', 'ignore'],
      env: { ...process.env, PYTHONUTF8: '1', PYTHONIOENCODING: 'utf-8', PYTHONDONTWRITEBYTECODE: '1' },
    });
    const chunks = [];
    let size = 0;
    let done = false;
    function fail() {
      if (done) return;
      done = true;
      clearTimeout(timer);
      try { child.kill(); } catch {}
      reject(new Error('战况图渲染失败'));
    }
    const timer = setTimeout(fail, timeoutMs);
    child.on('error', fail);
    child.stdin.on('error', fail);
    child.stdout.on('data', (chunk) => {
      size += chunk.length;
      if (size > 4 * 1024 * 1024) return fail();
      chunks.push(chunk);
    });
    child.on('close', (code) => {
      if (done) return;
      const result = Buffer.concat(chunks).toString('ascii').trim();
      if (code !== 0 || !/^iVBORw0KGgo[A-Za-z0-9+/]+={0,2}$/.test(result)) return fail();
      clearTimeout(timer);
      done = true;
      resolve(result);
    });
    child.stdin.end(JSON.stringify(view));
  });
}

const sending = new Set();
const queued = new Map();
let rendering = 0;

// 查询必须在宿主 3 秒钩子预算内给出文字兜底。自动出图不占用消息钩子。
async function sendCard(job, query = false) {
  const { sessionKey, id, revision, view, lan } = job;
  if (rendering >= 2 || sending.has(sessionKey)) return false;
  const started = Date.now();
  sending.add(sessionKey);
  rendering++;
  try {
    const image = await renderBattleCardBase64(view, query ? 1550 : 5000);
    const current = loadStore().active[sessionKey];
    if (!current || current.id !== id || current.status !== 'playing' || current.revision !== revision) return false;
    if (liveSettings().enableBattleCard === false) return false;
    const remaining = query ? 2350 - (Date.now() - started) : 6000;
    if (remaining < 100) return false;
    await postOneBotGroupMessage(sessionKey, [
      { type: 'image', data: { file: `base64://${image}` } },
    ], lan, remaining);
    return true;
  } catch {
    return false;
  } finally {
    rendering--;
    sending.delete(sessionKey);
    pumpCards();
  }
}

function pumpCards() {
  for (const [key, job] of queued) {
    if (rendering >= 2) break;
    if (sending.has(key)) continue;
    queued.delete(key);
    void sendCard(job);
  }
}

async function showTable(sessionKey, match, config, lines = [], query = false) {
  const view = battleView(match);
  const lan = config.allowLanHttpOneBot;
  if (config.enableBattleCard && fs.existsSync(RENDER_SCRIPT) && canSend(sessionKey, lan)) {
    const job = { sessionKey, id: match.id, revision: match.revision, view, lan };
    if (query) {
      if (await sendCard(job, true)) return { block: true };
      const current = loadStore().active[sessionKey];
      if (current?.status !== 'playing') return { block: true, reply: '这桌酒局已经结束' };
      return { block: true, reply: formatStatusPanel(battleView(current)) };
    }
    // 同一群只留最新帧。文字和操作结果随钩子立即回复，网关掉线也不会丢失战况。
    if (queued.size < 32 || queued.has(sessionKey)) {
      queued.set(sessionKey, job);
      pumpCards();
    }
  }
  return { block: true, reply: [...lines, formatStatusPanel(view)].join('\n') };
}

const reply = (text) => ({ block: true, reply: text });
const pass = () => ({ block: false });
const validId = (id) => typeof id === 'string' && !!id && !Object.hasOwn(Object.prototype, id) && id.length <= 128;

function cleanCommand(text, mentions) {
  let s = String(text || '').trim();
  if (s.startsWith('@') || s.startsWith('＠')) {
    recordSelfIdsFromMentions(mentions);
    const meta = loadBotMeta();
    const m = /^[@＠]([^\s]+)\s+/.exec(s);
    if (m && (meta.selfIds.has(m[1]) || meta.nameHints.includes(m[1]))) s = s.slice(m[0].length);
  }
  return s.replace(/^[\/／]\s*/, '').trim();
}

function parseChallenge(clean, mentions) {
  const text = clean.slice(2).trim();
  const pve = /^(?:(微醺|狂饮|地狱)(?:\s+|$))?(\d+)?$/.exec(text);
  const others = mentions.filter((m) => m && !m.isSelf && (m.userId || m.qq || m.id));
  if (others.length > 1) return { error: '一桌只坐两位，请只 @一位群友' };
  if (pve && !others.length) return { difficulty: pve[1] || '微醺', stake: pve[2] ? Number(pve[2]) : null };
  const target = /^[@＠](.+?)(?:\s+(\d+))?$/.exec(text);
  if (!target && !(others.length && pve && !pve[1])) {
    return { error: '试试「拼酒 狂饮 10」或「拼酒 @群友 10」' };
  }
  const raw = target?.[1]?.trim() || '';
  const num = target?.[2] ?? pve?.[2];
  // 有结构化提及时也不能把误输的负数、小数或带单位的赌注静默当作默认押分。
  if (/\s+[+\-−]?\d/.test(raw) && !others.some((m) => [m.name, m.card, m.nickname].includes(raw))) {
    return { error: '请用正整数填写赌注，例如「拼酒 @群友 10」' };
  }
  if (raw && !others.length && isBotSelfTarget({ targetRaw: raw, mentions }) && mentions.some((m) => m?.isSelf)) {
    return { difficulty: '微醺', stake: num ? Number(num) : null };
  }
  return { raw, mention: others[0], stake: num ? Number(num) : null };
}

function findTarget(spec, ctx, config, members) {
  const { raw, mention } = spec;
  const id = String(mention?.userId ?? mention?.qq ?? mention?.id ?? '').trim();
  let target;
  if (id) {
    if (members.length && !members.some((m) => String(m?.userId ?? m?.user_id ?? m?.id) === id)) {
      return { error: '只能邀请本群的群友' };
    }
    const name = collectKnownMembers(ctx.sessionKey, config, null, members).get(id)?.primaryName;
    target = { id, name: name || mention.card || mention.name || '群友', liveVerified: members.length > 0 };
  } else {
    if (raw === String(ctx.userId)) return { error: '不能跟自己拼酒' };
    target = resolveMemberTarget(raw, ctx.sessionKey, config, members);
  }
  if (isBotSelfTarget({ targetRaw: raw, targetId: target.id, targetName: target.name, mentions: ctx.mentions })) {
    return { bot: true };
  }
  if (target.error) return target;
  if (!validId(target.id)) return { error: '请直接 @一位群友' };
  return target;
}

function checkPlayers(store, sessionKey, match, config, deferTarget = false) {
  const players = match.players.filter((p) => !p.bot);
  for (const p of players) p.key = resolveCanonicalUserKey(sessionKey, p.id, match);
  if (match.mode === 'pvp') {
    const [a, b] = players;
    if (a.id === b.id || a.key === b.key ||
        resolveCanonicalUserKey(sessionKey, a.id) === resolveCanonicalUserKey(sessionKey, b.id)) {
      return '不能跟自己或已绑定到同一身份的账号拼酒';
    }
    if (isUserBannedByGroupBan(sessionKey, b.id, false)) return '对方当前被禁言，无法参与拼酒';
    if (players.some((p) => store.daily.pvp[p.key] >= config.maxDailyPvpPerUser)) {
      return '有选手已达到今天的双人拼酒上限，明天再来吧';
    }
  }
  if (match.scoreMode !== 'luck') return '';
  if (!config.enableDailyLuckLink || !isDailyLuckInstalled({ bypassCache: true })) return '今日人品联动已关闭，请重新开局';
  if (match.luckDate !== store.daily.date) return '邀请已跨北京时间零点，请重新测人品再开局';
  if (match.mode === 'pve') {
    if (!config.enablePveLuckBet || !config.pveDailyLuckLimit) return '单人押人品已关闭，可直接发「拼酒」免押开局';
    if (store.daily.pve[players[0].key] >= config.pveDailyLuckLimit) return '今天单人押人品的次数已用完，仍可免押开局';
  }
  const luck = readJsonSafe(LUCK_STORE_FILE);
  for (const p of players) {
    if (deferTarget && p === players[1]) continue;
    p.luckKey = resolveEffectiveLuckKey(sessionKey, p.id, luck, match);
    if (!luck || luck.date !== match.luckDate || !Number.isFinite(luck.users?.[p.luckKey]?.score)) {
      return match.mode === 'pvp' ? '参赛双方需先抽取今日人品，请发「人品」' : '你还没测今日人品，先发「人品」或免押开局';
    }
  }
  if (players[1]?.luckKey === players[0].luckKey) return '双方不能使用同一人品账户';
  return '';
}

function challenge(ctx, clean, store, config, members) {
  const { sessionKey, userId, senderName, mentions, log } = ctx;
  const isPrivate = ctx.kind === 'private';
  if (store.active[sessionKey]) return reply(isPrivate ? '当前已有一桌拼酒，请发「酒局」查看' : '本群已有一桌拼酒，请发「酒局」查看');
  const spec = parseChallenge(clean, mentions);
  if (spec.error) return reply(spec.error);
  if (isPrivate && !spec.difficulty) {
    return reply('私聊仅支持单人向老板娘踢馆（PvE），直接发「拼酒」「拼酒 狂饮」「拼酒 地狱」即可开桌；双人 PvP 请在群聊中发起');
  }
  const target = spec.difficulty ? { bot: true } : findTarget(spec, ctx, config, members);
  if (target.error) return reply(safeName(target.error));
  const pve = !!target.bot;
  const stake = spec.stake ?? (pve ? 0 : config.defaultStake);
  if (spec.stake !== null && (!Number.isSafeInteger(stake) || stake <= 0)) return reply('赌注须为正整数，不押注请直接发「拼酒」');
  if (pve && stake > config.pveMaxLuckStake) return reply(`单人单局最多押 ${config.pveMaxLuckStake} 分`);
  if (!pve && (stake < config.minStake || stake > config.maxStake)) {
    return reply(`双人赌注须在 ${config.minStake}~${config.maxStake} 之间`);
  }
  const linked = stake > 0 && config.enableDailyLuckLink && isDailyLuckInstalled({ bypassCache: true });
  const me = safeName(resolveDisplayName(sessionKey, userId, config, senderName, members));
  const botName = pve ? safeName(config.botTavernName || loadBotMeta().tavernName) : '';
  const match = {
    id: crypto.randomUUID(), mode: pve ? 'pve' : 'pvp', difficulty: pve ? spec.difficulty || '微醺' : '',
    scoreMode: !stake ? 'none' : linked ? 'luck' : 'standalone', stake,
    luckDate: linked ? store.daily.date : '', syncCrossPlatformIdentity: config.syncCrossPlatformIdentity,
    status: 'waiting', createdAt: Date.now(),
    players: [
      { id: userId, name: me },
      pve ? { id: 'tavern-bot', name: botName, bot: true } : { id: target.id, name: safeName(target.name) },
    ],
  };
  match.settlementId = settlementKey(match);
  const error = checkPlayers(store, sessionKey, match, config, !pve && !target.liveVerified);
  if (error) return reply(error);
  if (!pve) {
    match.inviterIsOwner = ctx.isOwner === true;
    persistTurn(store, sessionKey, match, config, log);
    const invitation = `[${me}] 邀请 [${match.players[1].name}] 拼酒，押 ${stake} ${stakeUnit(match)}`;
    return history(`${invitation}\n请在 60 秒内发「接战」或「拒绝」，发起人可发「取消拼酒」`, invitation);
  }
  const lines = [`酒馆开门！${me} 向 ${botName} 踢馆`];
  startGame(store, match, config, lines);
  persistTurn(store, sessionKey, match, config, log);
  return showTable(sessionKey, match, config, lines);
}

function acceptInvite(store, sessionKey, match, config, log) {
  // 被禁言的发起人不能继续操作，避免应战后因无法发言而被判超时。
  const error = isUserBannedByGroupBan(sessionKey, match.players[0].id, match.inviterIsOwner)
    ? '发起人当前被禁言，无法参与拼酒' : checkPlayers(store, sessionKey, match, config);
  if (error) {
    removeMatch(store, sessionKey);
    return reply(`${error}，本次邀请已取消`);
  }
  const lines = ['接战成功！每轮结束交换先手'];
  startGame(store, match, config, lines);
  persistTurn(store, sessionKey, match, config, log);
  return showTable(sessionKey, match, config, lines);
}

function rules(config) {
  return [
    '酒鬼酒诡（群聊同人版） · 盲选三杯，谁先爆表谁输',
    '拼酒 [微醺/狂饮/地狱] [押分] · 不填押分即可免费踢馆（地狱档偶轮由老板娘先手）',
    `拼酒 @群友 [押分] · 默认 ${config.defaultStake} 分，60 秒内发「接战/拒绝」，逐轮交换先手`,
    '先手可换酒，首换免费，再换花 1 筹码。换规每轮一次，花 1 筹码。',
    '先出牌再喝 1~3。双方各喝一杯即换轮，终结牌直接换轮。酒量达到上限会吐魂，上限再加 10 是超醉线。',
    '每轮各摸一张牌。查验、祝福、天狱会锁定酒杯。第 4、7、10…轮更换场规。',
    `单步 ${config.turnTimeoutSec} 秒，超时判负折半。弃杯认输，双人可在 30 秒内相互同意散桌。`,
    '局内发「卡牌」速查自己的手牌和解锁条件，不重置倒计时。',
    '酒诡卡牌 / 酒诡场规 / 酒局 / 催酒 / 酒诡榜 / 我的酒量',
  ].join('\n');
}

function cardUsage(card) {
  return [card.cmd, ...['1', '2'].slice(0, card.targets)].join(' ');
}

function cardEffect(card) {
  return card.ends ? `${card.help}，结束本轮` : card.help;
}

function handGuide(match, player) {
  if (!player.hand.length) return '你当前没有手牌，本轮结束后会自动摸 1 张（看全部卡牌发「酒诡卡牌」）';
  const counts = new Map();
  for (const code of player.hand) counts.set(code, (counts.get(code) || 0) + 1);
  const fog = match.activeTwist === 'brain_fog' ? ' · 酒精脑雾（门槛已加 5）' : '';
  const lines = [`[${player.name}] 的手牌 · 当前醉度 ${player.drunk}${fog}`];
  for (const [code, count] of counts) {
    const card = CARDS[code];
    const req = effectiveReq(match, code);
    const state = player.drunk >= req ? '✅已解锁' : `🔒还差 ${req - player.drunk} 醉度`;
    const usage = card.targets ? ` · ${cardUsage(card)}` : '';
    lines.push(`${card.cmd} ×${count}${usage} · 门槛 ${req} · ${state} · ${cardEffect(card)}`);
  }
  return lines.join('\n');
}

function cardGuide() {
  return ['酒诡卡牌 · 括号内为基础醉度门槛，酒精脑雾时 +5',
    ...Object.values(CARDS).map((c) => {
      return `${cardUsage(c)}（${c.req}）${c.name !== c.cmd ? c.name + ' · ' : ''}${cardEffect(c)}`;
    }),
  ].join('\n');
}

function board(store, sessionKey) {
  const list = Object.values(store.stats[sessionKey] || {}).sort((a, b) =>
    b.wins - a.wins || b.overkills - a.overkills || a.losses - b.losses);
  if (!list.length) return '本群酒诡榜还空着，发「拼酒」开第一桌吧';
  return ['本群酒诡榜 · 按胜场排名', ...list.slice(0, 10).map((s, i) =>
    `${i + 1}. ${safeName(s.name)} · ${s.wins}胜 ${s.losses}负 · 超醉绝杀 ${s.overkills} 次`)].join('\n');
}

function myLevel(store, sessionKey, userId, config, isPrivate = false) {
  const key = resolveCanonicalUserKey(sessionKey, userId, config);
  const p = store.profiles[key] ?? {};
  const badges = profileBadges(p);
  const lv = levelOf(p.exp);
  const bonus = calcLevelBonus(lv);
  const next = lv < 20 ? `距离下一级还差 ${expForLevel(lv + 1) - (p.exp || 0)} EXP` : '酒量满级';
  const points = store.stats[sessionKey]?.[userId]?.points ?? DEFAULT_STANDALONE_POINTS;
  const lines = [
    `LV.${lv} ${titleOf(lv)} · ${p.exp || 0} EXP · ${next}`,
    `${p.wins || 0}胜 ${p.losses || 0}负 · ${isPrivate ? '当前' : '本群'}酒馆积分 ${points}`,
    `踢馆酒量 +${bonus.maxDrunkBonus} · 筹码 +${bonus.chipsBonus} · 起手 ${Math.min(config.maxHandSize, bonus.startHandCount)} 张`,
  ];
  if (badges.length) {
    const names = badges.map((code) => BADGES[code]).join(' · ');
    lines.push(`🏅 酒馆记录（${badges.length}/${Object.keys(BADGES).length}） ${names}`);
  }
  return lines.join('\n');
}

function act(store, sessionKey, match, command, args, config, log) {
  const player = match.players[match.turnIdx];
  const lines = [];
  let out = null;
  if (command === '换酒' || command === '换规') {
    const error = reroll(match, player, command === '换规', lines);
    if (error) return reply(error);
  } else if (command === '喝') {
    if (args.length !== 1 || !/^[123]$/.test(args[0])) return reply('请选择「喝 1」「喝 2」或「喝 3」');
    const pos = Number(args[0]) - 1;
    if (!available(match.cups[pos])) return reply('这杯已经喝掉或砸碎了');
    out = normalDrink(store, match, pos, lines);
  } else {
    const code = CARD_COMMANDS.get(command);
    const positions = args.map((s) => /^[123]$/.test(s) ? Number(s) - 1 : -1);
    const error = cardError(match, player, code, positions);
    if (error) return reply(error);
    out = playCard(store, match, code, positions, lines);
    if (out === null && CARDS[code].ends) out = advanceRound(store, match, lines);
  }
  if (out !== null) return finishMatch(store, sessionKey, match, out, lines, `${match.players[out].name} 爆表吐魂`);
  appendBadgeNotices(match, lines);
  persistTurn(store, sessionKey, match, config, log);
  return showTable(sessionKey, match, config, lines);
}

const EXACT_COMMANDS = new Set([
  '接战', '拒绝', '应战', '拒战', '取消拼酒', '同意散桌', '换酒', '换规', '酒诡规则', '酒诡卡牌', '酒诡场规',
  '卡牌', '酒局', '催酒', '弃杯', '酒诡榜', '我的酒量', '终止拼酒',
]);

function splitCommandAndArgs(clean) {
  const compactSingle = /^(喝|查验|突破|祝福|天狱|吻)([123])$/.exec(clean);
  if (compactSingle) return [compactSingle[1], [compactSingle[2]]];
  const compactDouble = /^(双饮)([123])\s*([123])$/.exec(clean);
  if (compactDouble) return [compactDouble[1], [compactDouble[2], compactDouble[3]]];
  const [command, ...args] = clean.split(/\s+/);
  return [command, args];
}

async function handleMessage(ctx) {
  const { sessionKey, userId, mentions, log, isOwner } = ctx;
  const isPrivate = ctx.kind === 'private';
  const clean = cleanCommand(ctx.text, mentions);
  const [command, args] = splitCommandAndArgs(clean);
  const opening = /^拼酒(?:\s|[@＠]|$)/.test(clean);
  if (!opening && !EXACT_COMMANDS.has(clean) && command !== '喝' && !CARD_COMMANDS.has(command)) return pass();
  if (!isPrivate && isUserBannedByGroupBan(sessionKey, userId, isOwner)) return pass();
  const config = normalizeConfig(ctx.config);
  if (clean === '酒诡规则') return reply(rules(config));
  if (clean === '酒诡卡牌') return reply(cardGuide());
  if (clean === '酒诡场规') return reply(Object.values(TWISTS).map((t) => `${t.name} · ${t.help}`).join('\n'));

  // 等待成员表后重新读盘，不让旧快照覆盖等待期间的出牌、应战或超时。
  const needMembers = !isPrivate && ((opening && (/[@＠]/.test(clean) || mentions.length)) || (clean === '终止拼酒' && !isOwner));
  const members = needMembers ? await fetchLiveGroupMembers(ctx.getGroupMembers) : [];
  if (needMembers && isUserBannedByGroupBan(sessionKey, userId, isOwner)) return pass();
  const store = loadStore();
  if (clean === '酒诡榜') return reply(isPrivate ? '酒诡榜仅在群聊中可用，私聊可发「我的酒量」查看个人等级与酒馆记录' : board(store, sessionKey));
  if (clean === '我的酒量') return reply(myLevel(store, sessionKey, userId, config, isPrivate));
  const match = store.active[sessionKey];
  // 通用短指令先判归属，旁观者和其他插件的消息不能触发过期清理或补结算。
  const idx = match?.players?.findIndex((p) => !p.bot && p.id === userId) ?? -1;
  if (clean === '卡牌') {
    if (match?.status !== 'playing' || idx < 0 || Date.now() >= deadline(match)) return pass();
    return reply(handGuide(match, match.players[idx]));
  }
  if ((clean === '接战' || clean === '拒绝') && (match?.status !== 'waiting' || idx !== 1)) return pass();
  if (match) {
    const stale = cleanupStaleMatch(store, sessionKey, match);
    if (stale) return stale;
  }
  if (opening) return challenge(ctx, clean, store, config, members);
  if (!match) return ['酒局', '终止拼酒'].includes(clean) ? reply(isPrivate ? '当前暂无酒局，发「拼酒」可以开桌' : '本群暂无酒局，发「拼酒」可以开桌') : pass();
  if (clean === '终止拼酒') {
    if (!isPrivate && !isOwner && !isGroupAdminMember(members, userId)) return reply('只有机器人主人、群主或群管理员可以终止拼酒');
    removeMatch(store, sessionKey);
    return history(isPrivate ? '已终止当前拼酒，不扣分' : '管理员已终止拼酒，不扣分', isPrivate ? '私聊无损终止拼酒' : '管理员无损终止拼酒');
  }
  if (match.status === 'waiting') {
    if (clean === '酒局' || clean === '催酒') return reply(`等待 ${match.players[1].name} 发「接战」或「拒绝」`);
    if (clean === '取消拼酒') {
      if (idx !== 0) return reply('只有发起人可以撤回邀请');
      removeMatch(store, sessionKey);
      return reply('已取消拼酒邀请');
    }
    const isAccept = clean === '接战' || clean === '应战';
    const isDecline = clean === '拒绝' || clean === '拒战';
    if (!isAccept && !isDecline) return pass();
    if (idx !== 1) return reply('仅被邀请的群友可以接战或拒绝');
    if (isDecline) {
      removeMatch(store, sessionKey);
      return reply('已拒绝拼酒，酒桌收起了');
    }
    return acceptInvite(store, sessionKey, match, config, log);
  }

  if (clean === '酒局') return showTable(sessionKey, match, config, [], true);
  const current = match.players[match.turnIdx];
  if (clean === '催酒') return reply(`轮到 [${current.name}]，剩余 ${Math.max(0, Math.ceil((deadline(match) - Date.now()) / 1000))} 秒`);
  if (idx < 0) return pass();
  if (clean === '弃杯') return finishMatch(store, sessionKey, match, idx, [], `${match.players[idx].name} 弃杯认输`);
  if (clean === '同意散桌' || clean === '取消拼酒') {
    if (match.mode !== 'pvp') return reply('单人踢馆可发「弃杯」认输');
    const now = Date.now();
    const prev = match.drawRequest;
    if (prev && now - prev.at < CANCEL_REQUEST_TIMEOUT_MS) {
      if (prev.idx === idx) return reply('已发起散桌，请等另一位选手确认');
      if (clean === '同意散桌') {
        removeMatch(store, sessionKey);
        return history('双方同意散桌，本局平局，不扣分', '拼酒双方同意散桌');
      }
      return reply('对方已提出散桌，发「同意散桌」即可确认');
    }
    match.drawRequest = { idx, at: now };
    saveStore(store);
    return reply(`请 [${match.players[1 - idx].name}] 在 30 秒内回复「同意散桌」，不重置行动计时`);
  }
  if (clean === '应战' || clean === '拒战') return reply('酒局已经开始');
  if (idx !== match.turnIdx) return reply(`现在轮到 [${current.name}] 行动`);
  return act(store, sessionKey, match, command, args, config, log);
}

async function onMessage(ctx) {
  const userId = String(ctx.userId ?? '').trim();
  if ((ctx.kind !== 'group' && ctx.kind !== 'private') || !validId(userId) || !validId(ctx.sessionKey)) return pass();
  try {
    return await handleMessage({ ...ctx, userId, mentions: Array.isArray(ctx.mentions) ? ctx.mentions : [] });
  } catch {
    ctx.log?.('[booze-trick] 操作未完成，请检查酒馆及今日人品存档');
    try {
      const match = loadStore().active[ctx.sessionKey];
      if (match && pending(match, null)) {
        scheduleMatchTimer(ctx.sessionKey, match, ctx.log, true);
        return reply('裁决已保存，结算暂未完成，稍后自动重试。也可在控制台安全清理');
      }
    } catch {}
    return reply('酒馆暂时无法完成操作，请检查存档后重试');
  }
}

function viewStatus({ config } = {}) {
  const store = loadStore();
  const linked = normalizeConfig(config).enableDailyLuckLink && isDailyLuckInstalled();
  const top = Object.values(store.profiles).sort((a, b) => b.exp - a.exp).slice(0, 10)
    .map((p) => ({ name: p.name, lv: levelOf(p.exp), title: titleOf(levelOf(p.exp)), exp: p.exp }));
  const active = Object.entries(store.active).map(([sessionKey, m]) =>
    ({ sessionKey, mode: m.mode, status: m.status, round: m.round || 0 }));
  return { activeCount: active.length, active, scoreMode: linked ? 'daily-luck' : 'standalone', top, storeFile: STORE_FILE };
}

if (process.env.QQ_CAT_PLUGIN_SANDBOX === '1' || process.env.BOOZE_TRICK_RESTORE_TIMERS === '1') {
  // 存档损坏不能影响同宿主的其他插件，更不能用空存档覆盖原件。
  try { restoreActiveTimers(); } catch {}
}

export default {
  ...EXTENSION_META,
  description: '灵感源自《酒鬼女神的酒诡》的 0-Token 群聊拼酒博弈：3 杯盲选拼酒 + 越醉越强酒诡卡 + 每 3 轮酒馆异变场规 + 超醉绝杀 + 16-bit 像素酒馆战况卡；支持 PvE 单人踢馆与 PvP 群友互灌，支持可选联动今日人品（daily-luck）。非官方同人二创，仅供群聊娱乐，强烈建议在 Steam 支持正版原作！',
  module: 'daily',
  capsuleId: 'booze-trick',
  author: 'evencyan',
  license: 'MIT',
  homepage: '',
  tags: ['娱乐', '游戏', '拼酒', '轮盘', '人品联动'],
  menuGroup: '娱乐互动',
  menuAliases: ['酒鬼酒诡', '酒诡', '拼酒', '酒馆酒诡'],
  menuCommands: [
    { cmd: '拼酒', usage: '拼酒 / 拼酒 狂饮 [赌注] / 拼酒 @某人 [赌注]', desc: '单人向酒馆老板娘（0-Token 本地 AI）发起 PvE 拼酒（群聊/私聊均可），或在群聊 @群友发起 PvP 拼酒对决', scope: 'both' },
    { cmd: '接战 / 拒绝 / 取消拼酒', usage: '接战 / 拒绝 / 取消拼酒（局内可双方「同意散桌」）', desc: '接受、拒绝或撤回 PvP 拼酒邀请，局内协商平局散桌', scope: 'group' },
    { cmd: '喝 1~3 / 换酒 / 换规', usage: '喝 1 | 喝 2 | 喝 3 / 换酒 / 换规', desc: '轮到你时选杯干杯，或消耗筹码重随酒单/重随当前酒馆异变场规（每轮首次换酒免费）', scope: 'both' },
    { cmd: '使用酒诡卡', usage: '卡牌 / 查验 1 / 醒酒 / 双饮 1 2 / 突破 1 / 祝福 1 / 天狱 1 / 混乱 / 吻 1', desc: '局内发「卡牌」速查自己的手牌，达到醉度门槛即可出牌', scope: 'both' },
    { cmd: '酒诡规则 / 酒诡榜 / 我的酒量', usage: '酒诡规则 / 酒诡卡牌 / 酒诡场规 / 酒局 / 催酒 / 弃杯 / 酒诡榜 / 我的酒量', desc: '查看规则、卡牌与场规说明、当前像素战况卡、本群酒鬼排行与个人酒量等级 LV', scope: 'both' },
    { cmd: '终止拼酒', usage: '终止拼酒', desc: '管理员强制中止本群当前拼酒对局（私聊可自行终止，不扣分）', scope: 'both', ownerOnly: true },
  ],
  settings,
  hooks: { onMessage },
  actions: {
    viewStatus: { label: '查看酒馆状态', description: '查看活跃酒局、人品联动、酒量等级前十与存档路径', run: viewStatus },
    clearActive: {
      label: '安全清理活跃酒局',
      description: '补完已裁决的结算，保留失败局并重试，其余邀请和对局无损清理',
      run: ({ log } = {}) => recoverActive(true, log),
    },
  },
};

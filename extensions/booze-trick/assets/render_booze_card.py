#!/usr/bin/env python3
"""酒鬼酒诡 · 纯 Pillow 像素战况卡。输入为公开盘面，输出 PNG。"""
import argparse
import base64
import io
import json
import os
import sys
from functools import lru_cache

from PIL import Image, ImageDraw, ImageFont


FONT_CANDIDATES = [
    # Windows CJK fonts
    r'C:\Windows\Fonts\msyhbd.ttc',
    r'C:\Windows\Fonts\simhei.ttf',
    r'C:\Windows\Fonts\msyh.ttc',
    # macOS CJK fonts
    '/System/Library/Fonts/PingFang.ttc',
    '/System/Library/Fonts/STHeiti Medium.ttc',
    '/System/Library/Fonts/Hiragino Sans GB.ttc',
    # Linux CJK fonts
    '/usr/share/fonts/opentype/noto/NotoSansCJK-Bold.ttc',
    '/usr/share/fonts/noto-cjk/NotoSansCJK-Bold.ttc',
    '/usr/share/fonts/truetype/wqy/wqy-zenhei.ttc',
    '/usr/share/fonts/truetype/wqy/wqy-microhei.ttc',
]


def _supports_cjk(font: ImageFont.FreeTypeFont) -> bool:
    try:
        missing = font.getmask('\u0378')
        sample = font.getmask('中')
        if sample.size[0] == 0 or sample.size[1] == 0:
            return False
        if sample.size == missing.size and bytes(sample) == bytes(missing):
            return False
        return True
    except Exception:
        return False


@lru_cache(maxsize=32)
def load_font(size: int) -> ImageFont.FreeTypeFont:
    for fp in FONT_CANDIDATES:
        if os.path.exists(fp):
            try:
                f = ImageFont.truetype(fp, size)
                if _supports_cjk(f):
                    return f
            except Exception:
                continue
    raise RuntimeError('未找到可用的中文字体，回退纯文字战报')


def strip_unsupported_emoji(text: str) -> str:
    out = []
    for ch in str(text or ''):
        cp = ord(ch)
        if cp >= 0x1F000 or (0x2600 <= cp <= 0x27BF) or cp in (0xFE0E, 0xFE0F, 0x200D):
            continue
        out.append(ch)
    return ''.join(out).strip()


W, H = 960, 620
NIGHT = '#130D1C'
TIMBER = '#24162E'
GOLD = '#E5A93C'
PINK = '#E8558F'
VIOLET = '#9B6BFF'
CYAN = '#4FD1E5'
FIRE = '#F05252'
CREAM = '#FFE7AA'
INK = '#0C0815'
SOFT = '#D3B9DE'
WHITE = '#FFF1E0'

DRINKS = {
    'water': ('气泡水', -3, CYAN, '#2383B2'),
    'beer': ('果啤', 2, '#FFCF5D', '#CD732D'),
    'plum': ('梅酒', 4, '#F683B1', '#AF3E7E'),
    'gin': ('金酒', 6, '#7BDFB2', '#30867C'),
    'vodka': ('烈酒', 8, '#FF9853', '#D34932'),
    'hell_spirit': ('地狱生命之水', 9, FIRE, '#A01E43'),
}


def rect(draw, x, y, w, h, color):
    if w > 0 and h > 0:
        draw.rectangle((x, y, x + w - 1, y + h - 1), fill=color)


def panel(draw, x, y, w, h, bg, rim, cut=6, border=2):
    """两级台阶切角，所有装饰落在整数像素。"""
    def shape(l, t, width, height, c, color):
        rect(draw, l + c, t, width - 2 * c, height, color)
        rect(draw, l, t + c, width, height - 2 * c, color)
        k = (c + 1) // 2
        rect(draw, l + k, t + k, width - 2 * k, height - 2 * k, color)
    shape(x, y, w, h, cut, rim)
    shape(x + border, y + border, w - border * 2, h - border * 2,
          max(1, cut - border), bg)


def label(draw, xy, value, size, color, width, anchor='mm', minimum=13, shadow=False):
    text = strip_unsupported_emoji(value).replace('\n', ' ')[:160]
    font = load_font(size)
    while size > minimum and draw.textlength(text, font=font) > width:
        size -= 1
        font = load_font(size)
    if draw.textlength(text, font=font) > width:
        while text and draw.textlength(text + '…', font=font) > width:
            text = text[:-1]
        text += '…'
    if shadow:
        draw.text((xy[0] + 2, xy[1] + 2), text, font=font, anchor=anchor, fill=INK)
    draw.text(xy, text, font=font, anchor=anchor, fill=color)


def sparkle(draw, x, y, color, s=2):
    rect(draw, x - s, y - s * 3, s * 2, s * 6, color)
    rect(draw, x - s * 3, y - s, s * 6, s * 2, color)
    rect(draw, x - s, y - s, s * 2, s * 2, CREAM)


def sprite(draw, xy, rows, palette, scale=3):
    for y, row in enumerate(rows):
        for x, symbol in enumerate(row):
            if symbol in palette:
                rect(draw, xy[0] + x * scale, xy[1] + y * scale, scale, scale, palette[symbol])


def mug(draw, x, y, scale):
    sprite(draw, (x, y), [
        '...vv.....pp.....',
        '....v....pp......',
        '...p...pp..p.....',
        '..p..ppwwppwp....',
        '.pppwwwwwwwwpp...',
        '.pwwwwwwwwwwwp...',
        '.ppwywwwwwyppaaa.',
        '..yygywwgyygyaay.',
        '..oygywygyygo..y.',
        '..oygyyygyygo..y.',
        '..oygyyygyygo.aa.',
        '..oaygyygyyaaaa..',
        '..oaaayyaaaao....',
        '..googgggoog.....',
        '...aaaaaaaaa.....',
    ], {'v': VIOLET, 'p': PINK, 'w': '#FFF5CF', 'y': '#FFBF43',
        'g': '#FFDF83', 'o': '#C25130', 'a': '#E77831'}, scale)


def header(draw, state):
    mug(draw, 26, 13, 4)
    label(draw, (110, 46), '酒鬼酒诡', 35, CREAM, 146, 'lm', shadow=True)
    label(draw, (270, 48), f"第 {state['round']} 轮", 23, GOLD, 105, 'lm')
    panel(draw, 389, 29, 193, 37, '#402036', '#A94B66')
    label(draw, (485, 47), state['modeLabel'], 18, '#FFB6C6', 174)
    twist = state.get('twist')
    rim = VIOLET if twist else '#79518A'
    panel(draw, 604, 16, 332, 64, '#301537' if twist else '#231632', rim, 8)
    if twist:
        for off in (617, 915):
            rect(draw, off, 27, 5, 10, PINK)
            rect(draw, off, 40, 5, 4, CREAM)
        label(draw, (770, 34), '异变  ·  ' + twist['name'], 21, '#FF91B9', 275, shadow=True)
        label(draw, (770, 60), twist['help'], 16, '#EBDAFF', 305)
    else:
        sparkle(draw, 630, 48, GOLD)
        sparkle(draw, 910, 48, GOLD)
        label(draw, (770, 47), f"常规酒局 · 距异变还差 {state['untilTwist']} 轮", 19, SOFT, 256)
    rect(draw, 20, 86, 920, 2, '#744438')
    for col in (30, 36, 923, 929):
        rect(draw, col, 85, 4, 4, GOLD)


def lock(draw, x, y):
    rect(draw, x + 2, y, 8, 8, '#A48AAB')
    rect(draw, x + 4, y + 2, 4, 6, '#392D45')
    rect(draw, x, y + 6, 12, 9, '#A48AAB')
    rect(draw, x + 5, y + 8, 2, 4, '#4C3753')


def player_panel(draw, p, x, active, first=False):
    border = GOLD if active else '#614169'
    panel(draw, x, 96, 450, 196, '#28162D' if active else '#21162C', border, 10, 3)
    rect(draw, x + 11, 101, 428, 2, '#6B422E' if active else '#3D2950')
    if active:
        sprite(draw, (x + 17, 118), ['p....', 'pp...', 'ppp..', 'pppp.', 'ppppp',
                                    'pppp.', 'ppp..', 'pp...', 'p....'], {'p': PINK}, 3)
    else:
        sparkle(draw, x + 24, 131, '#846493')
    # 先手固定在等级左侧，当前行动者仍由左侧箭头和外框指示。
    lv_x = x + 202
    name_x = x + 40
    name_end = lv_x
    if first:
        name_end = lv_x - 40
        panel(draw, name_end, 115, 34, 32, '#FFCD56', '#B96129', 5)
        rect(draw, name_end + 5, 117, 24, 2, '#FFF2A1')
        rect(draw, name_end + 5, 143, 24, 2, '#E99330')
        label(draw, (name_end + 17, 130), '先', 20, '#441C27', 26)
    name = strip_unsupported_emoji(p.get('name')) or '匿名群友'
    label(draw, (name_x, 130), name, 24, WHITE, name_end - name_x - 6, 'lm', 18, True)
    panel(draw, lv_x, 115, 148, 32, '#392242', '#86528A', 4)
    badge = f"LV.{p['lv']}  {p['title']}"
    label(draw, (x + 276, 130), badge, 16, '#EBC4FF', 136)
    sprite(draw, (x + 363, 120), ['.gggg.', 'gwwyyg', 'gwyoyg', 'gyyoyg',
                                 'gyyyyg', 'oggggo', '.oooo.'],
           {'g': GOLD, 'y': '#FECC55', 'w': CREAM, 'o': '#AA4924'}, 3)
    label(draw, (x + 410, 130), f"筹×{p['chips']}", 16, CREAM, 52)
    value = max(0, p['drunk'])
    cap = max(1, p['maxDrunk'])
    danger = value >= cap * 0.75
    fill = FIRE if danger else '#F0784E' if value >= cap * 0.5 else CYAN
    label(draw, (x + 18, 169), '醉度', 17, SOFT, 41, 'lm')
    label(draw, (x + 66, 168), f'{value} / {cap}', 22, fill, 156, 'lm')
    label(draw, (x + 430, 169), f'超醉线 +10  ({cap + 10})', 16, '#CC99FF', 185, 'rm')
    # 普通区与超醉区共用刻度，分隔处固定金色标尺。
    x0, width = x + 18, 414
    split = round(width * cap / (cap + 10))
    filled = round(width * min(value, cap + 10) / (cap + 10))
    rect(draw, x0 - 2, 186, width + 4, 27, INK)
    for i in range(0, width, 15):
        n = min(12, width - i)
        extra = i >= split
        rect(draw, x0 + i, 188, n, 23, '#49265D' if extra else '#473249')
        lit = min(n, max(0, filled - i))
        if lit:
            rect(draw, x0 + i, 188, lit, 21, PINK if extra else fill)
            rect(draw, x0 + i, 190, lit, 3, '#FFF2C9')
    for i in range(split, width, 10):
        rect(draw, x0 + i, 186, min(6, width - i), 2, VIOLET)
        rect(draw, x0 + i, 211, min(6, width - i), 2, VIOLET)
    rect(draw, x0 + split - 1, 183, 3, 33, GOLD)
    for i in range(4):
        left = x0 + i * 105
        if i >= len(p['hand']):
            panel(draw, left, 230, 98, 42, '#1C1125', '#39233E', 5)
            rect(draw, left + 42, 250, 14, 3, '#533854')
            continue
        card = p['hand'][i]
        ready = value >= card['req']
        panel(draw, left, 230, 98, 42, '#48314F' if ready else '#2B2134',
              '#E1A260' if ready else '#55415F', 5)
        if not ready:
            lock(draw, left + 8, 243)
        label(draw, (left + (49 if ready else 57), 250), f"{card['name']}({card['req']})",
              18 if ready else 16, CREAM if ready else '#AA98B3', 86 if ready else 68)


def tavern(draw):
    # 木墙、酒架、瓶子与两端的琥珀壁灯。
    panel(draw, 22, 303, 916, 244, '#211229', '#61344A', 9)
    for y in range(311, 431, 24):
        for x in range(28 - (52 if y % 48 == 23 else 0), 932, 104):
            left, right = max(28, x), min(932, x + 100)
            rect(draw, left, y, right - left, 20, '#30182D')
            rect(draw, left, y, right - left, 3, '#442139')
    for x in range(50, 930, 33):
        height = 22 + (x * 7 % 15)
        tint = ['#4C3760', '#2F4559', '#642E48', '#66402B'][x % 4]
        rect(draw, x - 3, 400 - height, 6, 13, tint)
        rect(draw, x - 5, 400 - height, 10, 3, '#835049')
        rect(draw, x - 8, 411 - height, 16, height - 11, tint)
        rect(draw, x - 5, 413 - height, 3, height - 16, '#90606B')
        rect(draw, x - 8, 393, 16, 5, '#6A4249')
    rect(draw, 28, 400, 904, 6, '#8B4644')
    rect(draw, 28, 406, 904, 5, '#442032')
    for x in (60, 900):
        for y in range(306, 332, 6):
            rect(draw, x - 3, y, 6, 4, '#966343')
        for width, height, color in [(60, 52, '#48202B'), (48, 60, '#63242D'), (36, 48, '#AA4335')]:
            rect(draw, x - width // 2, 358 - height // 2, width, height, color)
        rect(draw, x - 20, 333, 40, 6, '#4E2129')
        rect(draw, x - 15, 340, 30, 34, '#FF782E')
        rect(draw, x - 9, 344, 18, 26, '#FFC657')
        rect(draw, x - 4, 350, 8, 17, '#FFF4C1')
        rect(draw, x - 20, 375, 40, 6, '#512031')
        rect(draw, x - 12, 381, 24, 4, '#CC6635')
    for x in (212, 480, 748):
        panel(draw, x - 86, 310, 172, 125, '#160F25', '#603354', 26, 4)
        for y in (332, 358, 384):
            rect(draw, x - 78, y, 156, 3, '#2D1C3B')
        for dx in (-46, 44):
            rect(draw, x + dx, 318, 3, 108, '#382145')
    # 吧台的光边、木纹、杯垫和钉头。
    rect(draw, 26, 425, 908, 72, TIMBER)
    for i in range(5):
        rect(draw, 26, 425 + 14 * i, 908, 12, '#432136' if i % 2 else '#502538')
        for j in range(9):
            rect(draw, 32 + (i * 37 + j * 109) % 850, 429 + i * 14, 40, 2, '#6E3340')
    rect(draw, 26, 425, 908, 4, '#AE5541')
    for x in (212, 480, 748):
        rect(draw, x - 70, 438, 140, 6, '#1C1022')
        rect(draw, x - 56, 436, 112, 4, '#9A4E50')
        for dx, dy in [(-88, 412), (73, 329)]:
            sparkle(draw, x + dx, dy, '#BE6659', 1)


def goblet(draw, x, cup, index):
    used = cup.get('used') or cup.get('broken')
    shown = cup.get('revealed')
    name, _, bright, dark = DRINKS.get(cup.get('code'), ('暗杯', 0, VIOLET, '#5724A0'))
    if not shown:
        bright, dark = VIOLET, '#5724A0'
    if used:
        bright, dark = '#65526E', '#34243F'
    rim, reflection = ('#685574', '#806E90') if used else ('#AB93C9', '#FFF5D0')
    # 台阶杯脚、菱形杯梗与弧形玻璃碗。
    rect(draw, x - 38, 431, 76, 5, rim)
    rect(draw, x - 27, 427, 54, 5, reflection)
    rect(draw, x - 10, 407, 20, 21, rim)
    rect(draw, x - 5, 411, 5, 16, reflection)
    rect(draw, x - 15, 408, 30, 6, dark)
    shape = [(326, 55, 13), (339, 51, 26), (365, 47, 14), (379, 42, 10),
             (389, 35, 8), (397, 27, 7), (404, 18, 6)]
    for y, radius, height in shape:
        rect(draw, x - radius - 3, y, radius * 2 + 6, height, rim)
        rect(draw, x - radius + 2, y, radius * 2 - 4, height, '#372446' if y < 339 else dark)
        rect(draw, x - radius - 2, y, 5, height, reflection)
        if y >= 339:
            rect(draw, x - radius + 4, y, 10, height, bright)
            rect(draw, x + radius - 11, y, 6, height, bright)
    rect(draw, x - 61, 321, 122, 7, rim)
    rect(draw, x - 58, 321, 116, 3, reflection)
    rect(draw, x - 48, 339, 96, 10, bright)
    if not used:
        for j in range(7):
            rect(draw, x - 48 + 14 * j, 336 + (j % 2) * 4, 12, 5, bright)
        for dx, dy in [(-38, 351), (25, 347), (17, 385), (-27, 377)]:
            rect(draw, x + dx, dy, 10, 9, bright)
            rect(draw, x + dx, dy, 7, 3, reflection)
        for dx, dy in [(-24, 364), (31, 373), (9, 394), (-15, 392), (35, 361)]:
            rect(draw, x + dx, dy, 4, 4, reflection)
        rect(draw, x - 53, 327, 4, 22, reflection)
        sparkle(draw, x - 47, 323, CREAM, 2)
    if used:
        panel(draw, x - 48, 350, 96, 43, '#291829', '#99667E')
        label(draw, (x, 371), '已碎' if cup.get('broken') else '已饮', 25, '#E5979F', 87)
    elif not shown:
        sprite(draw, (x - 15, 353), [
            '.wwww.', 'ww..ww', '....ww', '...ww.', '..ww..', '..ww..', '......', '..ww..',
        ], {'w': WHITE}, 5)
    else:
        degree = cup.get('degree', 0)
        label(draw, (x, 369), f'{degree:+d}', 31, WHITE, 76, shadow=True)
    mult = int(cup.get('mult', 1))
    if mult > 1:
        panel(draw, x - 119, 334, 57, 31, '#4F2439', GOLD, 5)
        label(draw, (x - 91, 349), f'×{mult}', 18, CREAM, 48)
    if cup.get('transformed'):
        panel(draw, x + 60, 369, 65, 30, '#432451', VIOLET, 5)
        sparkle(draw, x + 74, 384, PINK, 2)
        label(draw, (x + 101, 384), '天狱', 16, '#F7D7FF', 35)
    panel(draw, x - 115, 452, 230, 37, '#211328', '#74415C' if used else bright, 5)
    detail = '已碎' if cup.get('broken') else '已饮' if used else name if shown else '暗杯'
    label(draw, (x, 470), f'{index}号  ·  {detail}', 20, SOFT if used else WHITE, 211)


def render_card(state):
    image = Image.new('RGB', (W, H), NIGHT)
    draw = ImageDraw.Draw(image)
    panel(draw, 1, 1, W - 2, H - 2, NIGHT, GOLD, 12, 3)
    for x in (10, W - 14):
        for y in (13, H - 18):
            rect(draw, x, y, 5, 5, GOLD)
    header(draw, state)
    first_idx = state.get('firstIdx')
    for i, p in enumerate(state['players']):
        player_panel(draw, p, 22 + 466 * i, state['turnIdx'] == i, first_idx == i)
    tavern(draw)
    for i, cup in enumerate(state['cups']):
        goblet(draw, 212 + 268 * i, cup, i + 1)
    panel(draw, 30, 499, 900, 42, '#21182F', '#68436A', 5)
    label(draw, (107, 519), '本轮成分池', 19, GOLD, 132)
    rect(draw, 178, 507, 3, 26, '#694268')
    for i, item in enumerate(state['pool']):
        label(draw, (307 + 245 * i, 519), item, 19, WHITE, 230)
    panel(draw, 22, 556, 916, 49, '#3D1C33', '#A13E5C', 7)
    for x in (46, 59, 72):
        sprite(draw, (x, 570), ['p..', '.p.', '..p', '.p.', 'p..'], {'p': PINK}, 4)
    hint = state['hint']
    # 长昵称优先缩略人名，不能把右侧的有效杯号或操作提示裁掉。
    head, sep, actions = hint.partition(']')
    if sep and actions.lstrip().startswith(('｜', '·')) and len(head) > 18:
        hint = head[:17] + '…' + sep + actions
    label(draw, (503, 580), hint, 22, CREAM, 804, minimum=17, shadow=True)
    return image


def main():
    parser = argparse.ArgumentParser(description='生成酒鬼酒诡战况卡')
    parser.add_argument('--out', help='写入 PNG 文件。省略时向标准输出写入 PNG Base64')
    args = parser.parse_args()
    state = json.loads(sys.stdin.buffer.read().decode('utf-8-sig'))
    image = render_card(state)
    if args.out:
        os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
        image.save(args.out, format='PNG')
    else:
        output = io.BytesIO()
        image.save(output, format='PNG')
        sys.stdout.write(base64.b64encode(output.getvalue()).decode('ascii'))


if __name__ == '__main__':
    main()

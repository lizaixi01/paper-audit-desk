"""生成「审计先驱者」徽章 badges/pioneer.svg：python3 tools/badge_pioneer.py"""
import math
from pathlib import Path
W, H = 320, 360
cx, cy = 160, 168

def hexagon(r, cx=cx, cy=cy):
    pts = [(cx + r * math.sin(math.radians(a)), cy - r * math.cos(math.radians(a))) for a in range(0, 360, 60)]
    return 'M' + ' L'.join(f'{x:.1f},{y:.1f}' for x, y in pts) + ' Z'

def star(r1, r2, n, cx=cx, cy=cy, rot=0):
    pts = []
    for i in range(2 * n):
        r = r1 if i % 2 == 0 else r2
        a = math.radians(rot + i * 180 / n)
        pts.append((cx + r * math.sin(a), cy - r * math.cos(a)))
    return 'M' + ' L'.join(f'{x:.1f},{y:.1f}' for x, y in pts) + ' Z'

def laurel(side):
    """leaves tangent to an arc, tilted outward; side=-1 mirrors to the left."""
    out = []
    R = 124
    t0, t1 = 205, 92
    a0, a1 = math.radians(t0), math.radians(t1)
    x0, y0 = cx + side * R * math.sin(a0), cy - R * math.cos(a0)
    x1, y1 = cx + side * R * math.sin(a1), cy - R * math.cos(a1)
    sweep = 0 if side > 0 else 1
    out.append(f'<path d="M{x0:.1f},{y0:.1f} A{R},{R} 0 0 {sweep} {x1:.1f},{y1:.1f}" fill="none" stroke="#a87510" stroke-width="2.4" stroke-linecap="round"/>')
    n = 9
    for i in range(n):
        t = t0 - (t0 - t1) * i / (n - 1)
        a = math.radians(t)
        s_ = 1 - i * 0.04
        for k, off in ((1, 9), (-1, -9)):   # outer and inner leaf
            r = R + off * 0.9
            x = cx + side * r * math.sin(a)
            y = cy - r * math.cos(a)
            rot = side * (t - 180) + (-1 if side > 0 else 1) * 0 + k * side * 28
            rot = (t + 90 + k * 28) if side > 0 else (-(t + 90) - k * 28)
            out.append(f'<ellipse cx="0" cy="0" rx="{12*s_:.1f}" ry="{4.6*s_:.1f}" transform="translate({x:.1f},{y:.1f}) rotate({rot:.1f})" fill="url(#gold)" stroke="#7a5a10" stroke-width="0.7"/>')
    return '\n    '.join(out)

svg = f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" role="img" aria-label="审计先驱者徽章">
  <title>审计先驱者 · Paper Audit Pioneer</title>
  <defs>
    <linearGradient id="gold" x1="0" y1="0" x2="1" y2="1">
      <stop offset="0" stop-color="#fff6c8"/><stop offset=".35" stop-color="#f7d154"/>
      <stop offset=".7" stop-color="#d49a1c"/><stop offset="1" stop-color="#8a5f0c"/>
    </linearGradient>
    <linearGradient id="goldEdge" x1="0" y1="1" x2="1" y2="0">
      <stop offset="0" stop-color="#7a520a"/><stop offset=".5" stop-color="#ffe58a"/><stop offset="1" stop-color="#a87510"/>
    </linearGradient>
    <radialGradient id="core" cx=".5" cy=".38" r=".75">
      <stop offset="0" stop-color="#3b3fa8"/><stop offset=".55" stop-color="#1b1d5c"/><stop offset="1" stop-color="#080a24"/>
    </radialGradient>
    <radialGradient id="lens" cx=".38" cy=".32" r=".8">
      <stop offset="0" stop-color="#9fe8ff" stop-opacity=".55"/><stop offset=".6" stop-color="#2a7fd6" stop-opacity=".25"/><stop offset="1" stop-color="#0a1a4a" stop-opacity=".1"/>
    </radialGradient>
    <linearGradient id="ribbon" x1="0" y1="0" x2="0" y2="1">
      <stop offset="0" stop-color="#e0303f"/><stop offset="1" stop-color="#8e0f1c"/>
    </linearGradient>
    <filter id="glow" x="-30%" y="-30%" width="160%" height="160%">
      <feGaussianBlur stdDeviation="6" result="b"/><feMerge><feMergeNode in="b"/><feMergeNode in="SourceGraphic"/></feMerge>
    </filter>
    <filter id="shadow" x="-20%" y="-20%" width="140%" height="140%">
      <feDropShadow dx="0" dy="4" stdDeviation="5" flood-color="#000" flood-opacity=".45"/>
    </filter>
  </defs>

  <g filter="url(#shadow)">
    <!-- laurel -->
    {laurel(-1)}
    {laurel(1)}

    <!-- shield: outer gold hexagon, inner deep-blue core -->
    <path d="{hexagon(112)}" fill="url(#goldEdge)"/>
    <path d="{hexagon(104)}" fill="url(#gold)"/>
    <path d="{hexagon(96)}" fill="url(#core)"/>
    <path d="{hexagon(88)}" fill="none" stroke="#f7d154" stroke-opacity=".55" stroke-width="1.2" stroke-dasharray="2 4"/>

    <!-- pioneer star rays behind the lens -->
    <path d="{star(84, 18, 8, rot=22.5)}" fill="#f7d154" opacity=".10"/>
    <path d="{star(70, 10, 4, rot=45)}" fill="url(#gold)" opacity=".85" filter="url(#glow)"/>

    <!-- magnifier: the audit -->
    <g transform="rotate(-20 {cx} {cy})">
      <rect x="{cx-6}" y="{cy+34}" width="12" height="46" rx="5" fill="url(#gold)" stroke="#6b4808" stroke-width="1.2"/>
      <rect x="{cx-8}" y="{cy+30}" width="16" height="10" rx="2" fill="#6b4808"/>
    </g>
    <circle cx="{cx}" cy="{cy-6}" r="38" fill="#0b0e2c"/>
    <circle cx="{cx}" cy="{cy-6}" r="38" fill="url(#lens)"/>
    <circle cx="{cx}" cy="{cy-6}" r="38" fill="none" stroke="url(#goldEdge)" stroke-width="7"/>
    <!-- inside the lens: for-all and QED -->
    <text x="{cx}" y="{cy+6}" text-anchor="middle" font-family="Georgia, 'Times New Roman', serif" font-size="40" font-weight="700" fill="url(#gold)">∀</text>
    <rect x="{cx+14}" y="{cy+8}" width="8" height="8" fill="#ffe58a"/>
    <path d="M{cx-22},{cy-30} q10,-8 24,-6" fill="none" stroke="#fff" stroke-opacity=".6" stroke-width="3" stroke-linecap="round"/>

    <!-- top tag -->
    <text x="{cx}" y="{cy-58}" text-anchor="middle" font-family="'Helvetica Neue', Arial, sans-serif" font-size="10" font-weight="700" letter-spacing="2.5" fill="#ffe58a">PAPER AUDIT</text>

    <!-- ribbon -->
    <path d="M28,262 L62,252 L62,300 L28,310 L42,286 Z" fill="#7a0c17"/>
    <path d="M292,262 L258,252 L258,300 L292,310 L278,286 Z" fill="#7a0c17"/>
    <path d="M52,246 Q160,226 268,246 L268,294 Q160,274 52,294 Z" fill="url(#ribbon)" stroke="#ffe58a" stroke-width="2"/>
    <text x="{cx}" y="278" text-anchor="middle" font-family="'PingFang SC','Noto Sans SC','Microsoft YaHei',sans-serif" font-size="27" font-weight="900" letter-spacing="6" fill="#fff6c8" stroke="#5a0710" stroke-width=".6">审计先驱者</text>
    <text x="{cx}" y="330" text-anchor="middle" font-family="'Helvetica Neue', Arial, sans-serif" font-size="12" font-weight="700" letter-spacing="4" fill="#d49a1c">PIONEER · 2026</text>
  </g>
</svg>
'''
(Path(__file__).resolve().parents[1] / 'badges' / 'pioneer.svg').write_text(svg, encoding='utf-8')

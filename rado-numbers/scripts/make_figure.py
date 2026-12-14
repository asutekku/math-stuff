"""Draws figure.svg: a(n) - n for n = 9..499, coloured by which branch of the conjectured rule applies.

Run from the folder that holds terms.txt:   python scripts/make_figure.py
"""
import math

a = {}
for line in open('terms.txt'):
    if line[0] != '#':
        n, v = map(int, line.split())
        a[n] = v

W, H = 920, 470
L, R, T, B = 58, 24, 64, 48
X0, X1, Y0, Y1 = 0, 500, 0, 35
BLUE, ORANGE, INK, MUTED, GRID = '#257de0', '#f47230', '#191919', '#666666', '#e6e6e6'


def px(n):
    return L + (n - X0) / (X1 - X0) * (W - L - R)


def py(y):
    return H - B - (y - Y0) / (Y1 - Y0) * (H - T - B)


def high_branch(n):
    s = math.isqrt(n - 1) + 1
    return s * s - n in (1, 2, 4, 5, 7, 10, 13)


o = []
o.append(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
         f'font-family="-apple-system, Segoe UI, Helvetica, Arial, sans-serif" font-size="12">')
o.append('<title>a(n) minus n for n from 9 to 499</title>')
o.append(f'<rect width="{W}" height="{H}" fill="#ffffff"/>')
o.append(f'<text x="{L}" y="24" font-size="15" font-weight="600" fill="{INK}">How far a(n) sits above n, for n = 9 to 499</text>')
# legend
lx = L
o.append(f'<circle cx="{lx + 5}" cy="43" r="4" fill="{ORANGE}"/>'
         f'<text x="{lx + 15}" y="47" fill="{INK}">upper branch: ⌈√n⌉² − n is one of 1, 2, 4, 5, 7, 10, 13</text>')
o.append(f'<circle cx="{lx + 395}" cy="43" r="4" fill="{BLUE}"/>'
         f'<text x="{lx + 405}" y="47" fill="{INK}">lower branch: every other n</text>')
# grid and axes
for y in range(0, Y1 + 1, 5):
    o.append(f'<line x1="{L}" x2="{W - R}" y1="{py(y):.1f}" y2="{py(y):.1f}" stroke="{GRID}" stroke-width="1"/>')
    o.append(f'<text x="{L - 8}" y="{py(y) + 4:.1f}" text-anchor="end" fill="{MUTED}">{y}</text>')
for n in range(0, X1 + 1, 100):
    o.append(f'<text x="{px(n):.1f}" y="{H - B + 18}" text-anchor="middle" fill="{MUTED}">{n}</text>')
o.append(f'<text x="{(L + W - R) / 2:.1f}" y="{H - 10}" text-anchor="middle" fill="{MUTED}">n (number of squares on the left-hand side)</text>')
o.append(f'<text x="16" y="{(T + H - B) / 2:.1f}" text-anchor="middle" fill="{MUTED}" transform="rotate(-90 16 {(T + H - B) / 2:.1f})">a(n) − n</text>')
# guide curves sqrt(n) and 2 sqrt(n)
for k, label in ((1, '√n'), (2, '2√n')):
    pts = ' '.join(f'{px(n):.1f},{py(k * math.sqrt(n)):.1f}' for n in range(9, 500, 2) if k * math.sqrt(n) <= Y1)
    o.append(f'<polyline points="{pts}" fill="none" stroke="#b3b3b3" stroke-width="1.5" stroke-dasharray="5 4"/>')
# published / new divider
xd = px(60.5)
o.append(f'<line x1="{xd:.1f}" x2="{xd:.1f}" y1="{T}" y2="{H - B}" stroke="{INK}" stroke-width="1" stroke-dasharray="2 3"/>')
o.append(f'<text x="{xd - 6:.1f}" y="{T + 12}" text-anchor="end" fill="{INK}">in the OEIS</text>')
o.append(f'<text x="{xd + 6:.1f}" y="{T + 12}" fill="{INK}">new: a(61) to a(499)</text>')
# points: lower branch first so the sparser upper branch stays on top
for hb, colour in ((False, BLUE), (True, ORANGE)):
    for n in range(9, 500):
        if high_branch(n) == hb:
            o.append(f'<circle cx="{px(n):.1f}" cy="{py(a[n] - n):.1f}" r="2.4" fill="{colour}" stroke="#ffffff" stroke-width="0.6"/>')
o.append(f'<text x="{px(120):.1f}" y="{py(math.sqrt(120)) + 4:.1f}" text-anchor="middle" fill="{MUTED}" stroke="#ffffff" stroke-width="5" paint-order="stroke" stroke-linejoin="round">√n</text>')
o.append(f'<text x="{px(292):.1f}" y="{py(2 * math.sqrt(292)) - 10:.1f}" text-anchor="end" fill="{MUTED}">2√n</text>')
o.append('</svg>')
open('figure.svg', 'w', encoding='utf-8', newline='\n').write('\n'.join(o))
print('points:', 491, ' upper branch:', sum(high_branch(n) for n in range(9, 500)),
      ' max a(n)-n:', max(a[n] - n for n in range(9, 500)), ' min:', min(a[n] - n for n in range(9, 500)))

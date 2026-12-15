"""Compare ordered pairs of stationary snapshots of Q4 and its reversible path.

Run python -m pip install numpy Pillow and then python make_motion.py.
The GIF is written next to this file.
"""

from math import cos, log10, pi, sqrt

import numpy as np
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

SIZE = (840, 420)
S = 2
NAVY, TEXT, DIM = "#0B192B", "#FFF8E8", "#AEC3D9"
MINT, GOLD, CORAL = "#57E1C5", "#FFCA61", "#FF8977"
GRID = "#2A435F"


@lru_cache(None)
def font(size, style):
    windows, dejavu = {
        "body": ("segoeui", "DejaVuSans"),
        "bold": ("segoeuib", "DejaVuSans-Bold"),
        "mono": ("consola", "DejaVuSansMono"),
    }[style]
    for name in (f"C:/Windows/Fonts/{windows}.ttf", f"{dejavu}.ttf"):
        try:
            return ImageFont.truetype(name, S * size)
        except OSError:
            pass
    return ImageFont.load_default(size=S * size)


class Canvas:
    def __init__(self):
        self.image = Image.new("RGB", tuple(S * n for n in SIZE), NAVY)
        self.draw = ImageDraw.Draw(self.image)

    def label(self, x, y, text, size=17, color=TEXT, style="body", anchor="lm"):
        self.draw.text((S*x, S*y), text, color, font(size, style), anchor=anchor)

    def line(self, pts, color=GRID, width=1):
        self.draw.line([(round(S*x), round(S*y)) for x, y in pts],
                       color, round(S * width), joint="curve")

    def dot(self, x, y, r, color):
        self.draw.ellipse(((x-r)*S, (y-r)*S, (x+r)*S, (y+r)*S), color)

    def render(self):
        return self.image.resize(SIZE, Image.Resampling.LANCZOS)


COUNT = 96
Q = np.array([[-357728, 295735, 1126, 60867],
              [160327, -767390, 606361, 702],
              [194566, 238825, -759812, 326421],
              [2835, 232830, 152325, -387990]])/383160
B = np.zeros((4, 4))
for j, r in enumerate([10/9, 11/3, 9/7]):
    B[j, j+1] = B[j+1, j] = r
B -= np.diag(B.sum(axis=1))
u = np.array([-10, -1, 2, 9])
for matrix in (Q, Q.T, B):
    assert np.allclose(matrix.sum(axis=1), 0)
    assert np.allclose(matrix @ u, -u)
assert not np.allclose(Q @ Q.T, Q.T @ Q)
gamma = (701 - sqrt(158761))/126
assert np.isclose(-np.linalg.eigvalsh(B)[-3], gamma)


def pair_law(matrix):
    rates, vectors = np.linalg.eig(matrix)
    inverse = np.linalg.inv(vectors)

    def evaluate(t):
        # The stationary law is uniform for both generators.
        pairs = ((vectors * np.exp(rates*t)) @ inverse)/4
        assert np.max(np.abs(pairs.imag)) < 1e-12
        assert pairs.real.min() >= -1e-12
        assert np.allclose(pairs.sum(axis=1), .25)
        return pairs.real

    return evaluate


target, path = pair_law(Q), pair_law(B)


def tv(t):
    return np.abs(target(t)-path(t)).sum()/2


def point(t):
    return (609+189*(t-.2)/3.6, 170 + 52*(log10(.1)-log10(tv(t))))


timeline = [point(t) for t in np.linspace(.2, 3.8, 200)]
assert .135 < tv(.2) < .136 and .00013 < tv(3.8) < .00015


def matrix_plot(c, x0, title, law, color):
    c.label(x0+78, 96, title, 19, color, "bold", "mm")
    for j in range(4):
        c.label(x0+52*j, 132, str(j+1), 16, DIM, "mono", "mm")
        c.label(x0-39, 177+52*j, str(j+1), 16, DIM, "mono", "mm")
    for (a, b), probability in np.ndenumerate(law):
        x, y = x0+52*b, 177+52*a
        c.dot(x, y, 23, "#142A40")
        c.dot(x, y, 23*sqrt(4*probability), color)


def frame(i):
    gap = .2 + 1.8*(1-cos(2*pi*i/COUNT))
    c = Canvas()
    c.label(32, 34, "Two snapshots, sixteen possible pairs", 26, TEXT, "bold")
    c.label(804, 35, f"Time apart  {gap:.2f}", 19, GOLD, "mono", "rm")
    c.line([(34, 65), (806, 65)])
    matrix_plot(c, 77, "Irreversible chain", target(gap), MINT)
    matrix_plot(c, 327, "Reversible path", path(gap), CORAL)
    c.label(277, 388, "Rows give the first state and columns the second.", 17,
            DIM, "body", "mm")
    c.line([(532, 88), (532, 397)])
    c.label(673, 96, "Total variation distance", 18, TEXT, "bold", "mm")
    c.label(673, 132, f"{100*tv(gap):.3f}%", 25, GOLD, "mono", "mm")
    for tick in (10, 1, .1, .01):
        y = 170+52*(1-log10(tick))
        c.line([(609, y), (798, y)])
        c.label(601, y, f"{tick}%", 15, DIM, "mono", "rm")
    for t in (.2, 1.4, 2.6, 3.8):
        x, _ = point(t)
        c.label(x, 355, f"{t:.1f}", 15, DIM, "mono", "mm")
    c.line(timeline, GOLD, 2.5)
    x, y = point(gap)
    c.line([(x, y), (x, 337)], GOLD)
    c.dot(x, y, 8, NAVY)
    c.dot(x, y, 5.5, GOLD)
    c.label(705, 388, "Time apart", 17, DIM, "body", "mm")
    return c.render()


def save():
    # Keep one palette throughout so the labels do not shimmer between frames.
    palette = frame(0).quantize(colors=112)
    frames = [frame(i).quantize(palette=palette, dither=Image.Dither.NONE)
              for i in range(COUNT)]
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], duration=70, loop=0, disposal=1,
                   optimize=True)


if __name__ == "__main__":
    save()

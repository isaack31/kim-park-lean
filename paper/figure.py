"""Schematic of three choices of distinguished group, with sizes 0, 1, 4."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

path = Path(__file__).with_name('marking.pdf')
c = Canvas(str(path), pagesize=(384, 75), invariant=1)
c.setTitle('Three markings of the same root groups')
c.setAuthor('isaack31')
ink, grey, tint = map(HexColor, ['#182336', '#88929c', '#e5edf5'])


def vertex(x, y):
    c.setFillColor(ink)
    c.circle(x, y, 2.45, fill=1, stroke=0)


for selected in range(3):
    root = 64 + 128 * selected
    for i, size in enumerate([0, 1, 4]):
        x = root + 33 * (i - 1)
        marked = i == selected
        c.setStrokeColor(ink if marked else grey)
        c.setFillColor(tint)
        c.setLineWidth(1.5 if marked else .55)
        c.roundRect(x-12, 3, 24, 46, 4, stroke=1, fill=int(marked))
        c.setLineWidth(.85)
        c.setStrokeColor(ink)
        if size == 0:
            c.setDash(2.2, 2.6)
            c.line(root, 70, x, 49)
            c.setDash()
            c.circle(x, 26, 4.1)
            c.line(x-4, 21, x+4, 31)
        else:
            c.line(root, 70, x, 41)
            c.line(x, 41, x, 41-10*(size-1))
            for j in range(size):
                vertex(x, 41-10*j)
    vertex(root, 70)
c.showPage()
c.save()

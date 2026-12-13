#!/usr/bin/env python3
"""Gera assets/demo.gif e assets/print.png (820x460) da demo real.

Estilo: colcha de retalhos costurada à mão — faixas de tecidos
chapados (xadrez e floral simples), costura tracejada, fundo cru.
Sem gradientes nem efeitos.
"""
import subprocess
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

RAIZ = Path(__file__).resolve().parent.parent
LARG, ALT = 820, 460
CRU = (239, 227, 203)
TINTA = (74, 53, 32)
VINHO = (142, 74, 91)
CREME = (253, 246, 227)
TECIDOS = [(201, 111, 74), (122, 158, 126), (91, 127, 166),
           (142, 74, 91), (217, 164, 65)]


def fonte(tamanho, negrito=False):
    nomes = [
        "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf" if negrito
        else "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
    ]
    for nome in nomes:
        try:
            return ImageFont.truetype(nome, tamanho)
        except OSError:
            continue
    return ImageFont.load_default()


def faixa(d, y):
    """Faixa de retalhos: xadrez e floral chapados, alternando."""
    for i in range(20):
        x = i * 41
        d.rectangle([x, y, x + 40, y + 23], fill=TECIDOS[i % 5])
        if i % 2 == 0:
            for dx, dy in ((5, 5), (17, 13), (29, 5)):
                d.rectangle([x + dx, y + dy, x + dx + 5, y + dy + 5],
                            fill=CREME)
        else:
            cx, cy = x + 20, y + 12
            for dx, dy in ((0, -6), (6, 0), (0, 6), (-6, 0)):
                d.ellipse([cx + dx - 4, cy + dy - 4,
                           cx + dx + 4, cy + dy + 4], fill=CREME)
            d.ellipse([cx - 3, cy - 3, cx + 3, cy + 3], fill=VINHO)


def costura(d, x0, y0, x1, y1):
    """Retângulo de alinhavo: tracejado desenhado à mão, segmento a segmento."""
    passo, risco = 14, 8
    x = x0
    while x < x1:
        d.line([x, y0, min(x + risco, x1), y0], fill=VINHO, width=2)
        d.line([x, y1, min(x + risco, x1), y1], fill=VINHO, width=2)
        x += passo
    y = y0
    while y < y1:
        d.line([x0, y, x0, min(y + risco, y1)], fill=VINHO, width=2)
        d.line([x1, y, x1, min(y + risco, y1)], fill=VINHO, width=2)
        y += passo


def quadro(linhas, destaque=None):
    img = Image.new("RGB", (LARG, ALT), CRU)
    d = ImageDraw.Draw(img)
    faixa(d, 0)
    faixa(d, ALT - 24)
    costura(d, 24, 40, LARG - 25, ALT - 41)
    d.text((LARG // 2, 62), "ARA 398 · TOPOS E FEIXES EM DAFNY",
           font=fonte(16, negrito=True), fill=VINHO, anchor="mm")
    y = 92
    for i, linha in enumerate(linhas):
        cor = VINHO if i == destaque else TINTA
        f = fonte(15, negrito=linha.startswith("Retalho"))
        d.text((52, y), linha, font=f, fill=cor)
        y += 25
        if y > ALT - 70:
            break
    d.text((LARG // 2, ALT - 56), "Cada retalho, no seu lugar",
           font=fonte(14), fill=VINHO, anchor="mm")
    return img


def main():
    demo = subprocess.run([str(RAIZ / "bin" / "ara398"), "demo"],
                          capture_output=True, text=True, check=True).stdout
    linhas = [l for l in demo.splitlines() if l.strip()]
    # print.png: a primeira página da colcha (linhas iniciais da demo)
    quadro(linhas[:12]).save(RAIZ / "assets" / "print.png")
    # demo.gif: páginas de 12 linhas, costurando retalho a retalho,
    # ~15 s no total (25 quadros de 600 ms com repetições de respiro)
    paginas = [linhas[i:i + 12] for i in range(0, len(linhas), 12)]
    quadros = []
    for pagina in paginas:
        for reveladas in range(2, len(pagina) + 1, 2):
            quadros.append(quadro(pagina[:reveladas],
                                  destaque=reveladas - 1))
        quadros.append(quadro(pagina))
    while len(quadros) < 25:
        quadros.append(quadro(paginas[-1]))
    quadros = quadros[:25]
    quadros[0].save(RAIZ / "assets" / "demo.gif", save_all=True,
                    append_images=quadros[1:], duration=600, loop=0)
    print(f"demo.gif: {len(quadros)} quadros x 600 ms; print.png ok")


if __name__ == "__main__":
    main()

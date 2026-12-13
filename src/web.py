#!/usr/bin/env python3
"""Despachante web mínimo do ARA 398.

O núcleo matemático é todo em Dafny (src/ara398.dfy, verificado e
compilado pelo próprio Dafny); este arquivo só escuta em
127.0.0.1:3980 e repassa as rotas para o executável, porque o Dafny
não expõe um servidor HTTP na biblioteca padrão.
"""
import json
import subprocess
import sys
from http.server import BaseHTTPRequestHandler, HTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

RAIZ = Path(__file__).resolve().parent.parent
BIN = RAIZ / "bin" / "ara398"
ROTAS_API = {"resumo", "espacos", "colagem", "prefeixe",
             "feixificacao", "heyting"}


def rodar(*args):
    r = subprocess.run([str(BIN), *args], capture_output=True, text=True,
                       timeout=120)
    return r.stdout


class Manipulador(BaseHTTPRequestHandler):
    def responder(self, codigo, corpo, tipo="application/json; charset=utf-8"):
        dados = corpo.encode("utf-8")
        self.send_response(codigo)
        self.send_header("Content-Type", tipo)
        self.send_header("Content-Length", str(len(dados)))
        self.end_headers()
        self.wfile.write(dados)

    def do_GET(self):
        url = urlparse(self.path)
        if url.path == "/":
            self.responder(200, rodar("pagina"), "text/html; charset=utf-8")
        elif url.path.startswith("/api/"):
            rota = url.path[len("/api/"):]
            if rota not in ROTAS_API:
                self.responder(404, json.dumps({"erro": "rota desconhecida"}))
                return
            qs = parse_qs(url.query)
            aberto = qs.get("aberto", ["1"])[0]
            if aberto not in {"0", "1", "2", "3", "4"}:
                self.responder(400, json.dumps(
                    {"erro": "aberto deve ser inteiro entre 0 e 4"}))
                return
            self.responder(200, rodar("api", rota, aberto).strip())
        else:
            self.responder(404, json.dumps({"erro": "rota desconhecida"}))

    def do_POST(self):
        self.responder(405, json.dumps({"erro": "método não permitido"}))

    do_PUT = do_POST
    do_DELETE = do_POST

    def log_message(self, *args):
        pass


if __name__ == "__main__":
    porta = int(sys.argv[1]) if len(sys.argv) > 1 else 3980
    HTTPServer(("127.0.0.1", porta), Manipulador).serve_forever()

# Makefile do ARA 398 — Teoria dos topos e feixes em Dafny.

.PHONY: build verify test demo grafico serve clean

build:
	./bin/ara398 --version

verify:
	./bin/ara398 verificar

test:
	sh tests/testes.sh

demo:
	./bin/ara398 demo

grafico:
	./bin/ara398 grafico > assets/grafico.svg

serve:
	python3 src/web.py 3980

clean:
	rm -rf build

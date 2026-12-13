#!/bin/sh
# Testes de integração do ARA 398.
set -eu
cd "$(dirname "$0")/.."
falhas=0
total=0
conferir() {
    total=$((total + 1))
    if [ "$1" = "$2" ]; then
        :
    else
        falhas=$((falhas + 1))
        echo "FALHOU: $3 (esperado [$2], obtido [$1])"
    fi
}
contem() {
    total=$((total + 1))
    case "$1" in
        *"$2"*) : ;;
        *) falhas=$((falhas + 1)); echo "FALHOU: $3 não contém [$2]" ;;
    esac
}

conferir "$(./bin/ara398 --version)" "ARA 398 1.0.0" "versão"
demo=$(./bin/ara398 demo)
contem "$demo" "Cada retalho, no seu lugar" "demo slogan"
contem "$demo" "|F(X)| = 8" "demo feixe"
contem "$demo" "compatíveis em {2}: 8" "demo colagem"
contem "$demo" "não cola: nenhuma constante é 0 e 1" "demo constante"
contem "$demo" "4 seções globais (0,0), (0,1), (1,0), (1,1)" "demo feixificação"
contem "$demo" "¬¬{2} = X" "demo dupla negação"
contem "$demo" "vale nos 125 trios" "demo adjunção"
contem "$(./bin/ara398 espacos)" "3 valores-verdade" "espaços"
contem "$(./bin/ara398 colagem)" "colam em (1, 0, 1)" "colagem"
contem "$(./bin/ara398 prefeixe)" "quociente separado" "pré-feixe"
contem "$(./bin/ara398 feixificacao)" "produto dos talos" "feixificação"
contem "$(./bin/ara398 talos)" "Vizinhanças abertas: ponto 1 tem 2, ponto 2 tem 4" "talos"
contem "$(./bin/ara398 heyting)" "{1, 2} ⇒ {2} = {2, 3}" "heyting"
contem "$(./bin/ara398 api resumo)" '"linguagem":"Dafny"' "api resumo"
contem "$(./bin/ara398 api colagem)" '"compativeis":8' "api colagem"
contem "$(./bin/ara398 api heyting 1)" '"dupla_negacao":"{1, 2, 3}"' "api heyting"
contem "$(./bin/ara398 api heyting 0)" '"negacao":"{1, 2, 3}"' "api heyting vazio"
contem "$(./bin/ara398 pagina)" "Implicação de Heyting" "página"
contem "$(./bin/ara398 ajuda)" "grafico" "ajuda"
contem "$(./bin/ara398 testes)" "TODOS OS TESTES PASSARAM" "testes internos"

# grafico.svg gerado pelo núcleo deve ser byte-idêntico ao versionado
./bin/ara398 grafico > build/grafico-teste.svg
total=$((total + 1))
if ! cmp -s build/grafico-teste.svg assets/grafico.svg; then
    falhas=$((falhas + 1)); echo "FALHOU: grafico.svg difere do gerado"
fi

echo "Integração: $((total - falhas))/$total passaram"
[ "$falhas" -eq 0 ]

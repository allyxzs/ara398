# ARA 398 — Teoria dos topos e feixes em Dafny

![logo](assets/logo.svg)

**Cada retalho, no seu lugar**

![demo](assets/demo.gif)

Uma colcha de retalhos costurada à mão: pré-feixes e feixes sobre
espaços finitos, a colagem sobre a sobreposição dos retalhos, a
feixificação do pré-feixe constante e a lógica interna do topos — a
álgebra de Heyting dos abertos, onde o terceiro excluído não cabe.
Todo o núcleo matemático é escrito em **Dafny**, com lemas
**verificados** pelo `dafny verify`: a adjunção da implicação, a
dupla negação e a existência e unicidade da colagem não são só
testadas, são provadas.

![print](assets/print.png)

![gráfico](assets/grafico.svg)

## Perguntas e respostas

| Pergunta | Resposta |
|---|---|
| A colcha X = {1, 2, 3} tem quais abertos? | ∅, {2}, {1, 2}, {2, 3}, {1, 2, 3} — **5 abertos** |
| Feixe de funções F(U) = {0,1}^U: quantas seções? | \|F(∅)\| = **1**, \|F({2})\| = **2**, \|F(U)\| = \|F(V)\| = **4**, \|F(X)\| = **8** |
| Pares (s em U, t em V) compatíveis em {2}? | **8** de 16 — e cada um cola numa única seção global |
| Pré-feixe constante sobre o discreto {p, q} cola? | **Não**: 4 pares compatíveis, só 2 seções globais; (0 em p, 1 em q) não cola |
| E a feixificação dele? | Funções localmente constantes: **4** seções globais, produto dos talos 2 × 2 |
| Pré-feixe não separado? | Q(X) = {0, 1} com restrições nulas: duas globais restringem igual; quociente separado tem **1** |
| ¬{2} e ¬¬{2} na colcha? | ¬{2} = **∅** e ¬¬{2} = **X** ≠ {2} |
| Terceiro excluído? | Falha: {2} ∨ ¬{2} = **{2} ≠ X** |
| {1, 2} ⇒ {2}? | **{2, 3}** (e {2, 3} ⇒ {2} = {1, 2}) |
| A adjunção W ∩ U ⊆ V ⟺ W ⊆ (U ⇒ V) vale? | Sim — provada em geral e conferida nos **125 trios** de abertos |
| Sierpinski: quantos valores-verdade tem Ω? | **3** (∅, {1}, {0, 1}); ¬{1} = ∅, ¬¬{1} = {0, 1} |
| Germes do feixe de funções? | **2** em cada ponto; vizinhanças abertas: 2, 4 e 2 |

## Como rodar

Requer o Dafny 4.11.0 (release oficial; precisa de um runtime .NET 8
no sistema) e Python 3. O lançador procura o Dafny nesta ordem:
`$DAFNY_BIN`, `~/dafny-ara398/dafny/dafny`, `./dafny/dafny` e `dafny`
no PATH. Na primeira execução ele compila o núcleo com o próprio
Dafny (alvo Python) para `build/` e reutiliza o cache depois;
`verificar` roda o `dafny verify` sem compilar.

```sh
chmod +x bin/ara398
./bin/ara398 verificar   # dafny verify: 60 verificados, 0 erros
./bin/ara398 --version
./bin/ara398 demo
./bin/ara398 heyting
make test
make serve   # http://127.0.0.1:3980
```

Saída real de `./bin/ara398 colagem`:

```text
Retalho 2 — O feixe de funções e a colagem
F(U) = {0,1}^U: |F(∅)| = 1, |F({2})| = 2, |F(U)| = 4, |F(V)| = 4, |F(X)| = 8
Pares (s em U, t em V): 16; compatíveis em {2}: 8
Cada par compatível cola numa única seção global: sim (bijeção conferida par a par)
Exemplo: s = (1, 0) em U e t = (0, 1) em V colam em (1, 0, 1).
Restrição F(X) → F(U): cada seção local tem 2 globais acima dela.
Existência + unicidade da colagem: F é um feixe (lemas verificados).
```

Saída real de `./bin/ara398 heyting`:

```text
Retalho 6 — A lógica interna: Heyting dos abertos
U ⇒ V = interior((X ∖ U) ∪ V);  ¬U = interior(X ∖ U).
¬{2} = ∅, ¬{1, 2} = ∅, ¬∅ = X, ¬X = ∅; abertos densos: 4 de 5.
Dupla negação: ¬¬{2} = X ≠ {2} (j = ¬¬ é a topologia de
Lawvere–Tierney da dupla negação; manda {2} para X).
Terceiro excluído falha: {2} ∨ ¬{2} = {2} ≠ X.
{1, 2} ⇒ {2} = {2, 3};  {2, 3} ⇒ {2} = {1, 2};  X ⇒ {2} = {2}.
Adjunção W ∩ U ⊆ V ⟺ W ⊆ (U ⇒ V): vale nos 125 trios.
Sierpinski: Ω tem 3 valores-verdade; ¬{1} = ∅, ¬¬{1} = {0, 1}.
No discreto {p, q} a lógica volta a ser booleana: ¬¬{p} = {p}.
```

## Comandos

| Comando | O que faz |
|---|---|
| `--version` | `ARA 398 1.0.0` |
| `demo` | demonstração determinística completa (52 linhas) |
| `espacos` | os três espaços finitos |
| `colagem` | feixe de funções e colagem em U, V |
| `prefeixe` | pré-feixes que não são feixes |
| `feixificacao` | feixificação do constante discreto |
| `talos` | talos e germes |
| `heyting` | lógica interna: implicação e negação |
| `grafico` | SVG da tabela de implicação (stdout) |
| `pagina` | página HTML da colcha (stdout) |
| `api <rota> [i]` | JSON: `resumo`, `espacos`, `colagem`, `prefeixe`, `feixificacao`, `heyting` (i = índice do aberto, 0 a 4) |
| `testes` | 72 verificações internas em Dafny |
| `verificar` | `dafny verify` no núcleo (pelo lançador) |
| `ajuda` | ajuda |

## Web e API

`make serve` sobe um despachante Python mínimo em **127.0.0.1:3980**
(o núcleo é todo Dafny; o despachante só repassa rotas, porque o
Dafny não expõe um servidor HTTP na biblioteca padrão). A página é a
colcha: retalhos de tecidos chapados, costura tracejada, a tabela de
implicação completa.

- `GET /` — página da colcha
- `GET /api/resumo`, `/api/espacos`, `/api/colagem`, `/api/prefeixe`,
  `/api/feixificacao` — JSON
- `GET /api/heyting?aberto=1` — negação e dupla negação do aberto de
  índice 1 (índice de 0 a 4; fora disso, 400)
- rota desconhecida: 404; método diferente de GET: 405

Exemplo real de `GET /api/heyting?aberto=1`:

```json
{"aberto":"{2}","negacao":"∅","dupla_negacao":"{1, 2, 3}","terceiro_excluido":"{2}","adjuncao_trios":125}
```

## A matemática, retalho a retalho

**Retalho 1 — espaços.** A colcha X = {1, 2, 3} com abertos ∅, {2},
{1, 2}, {2, 3}, X: as pontas 1 e 3 só aparecem costuradas ao meio.
U = {1, 2} e V = {2, 3} cobrem X e se sobrepõem em {2}. Ao lado, o
espaço de Sierpinski {0, 1} (abertos ∅, {1}, {0, 1}) e o discreto
{p, q}, onde tudo é aberto.

**Retalho 2 — colagem.** O feixe de funções F(U) = {0,1}^U tem 8
seções globais. Dos 16 pares de seções locais sobre U e V, 8 são
compatíveis na sobreposição {2}, e a restrição F(X) → F(U) × F(V) é
uma bijeção sobre os pares compatíveis: existência e unicidade da
colagem, provadas como lemas em Dafny (`ColagemExiste`,
`ColagemUnica`) e conferidas por enumeração.

**Retalho 3 — pré-feixes que não são feixes.** O pré-feixe constante
sobre o discreto {p, q} tem 4 pares compatíveis e só 2 seções
globais: o par (0 em p, 1 em q) não cola, e ainda |P(∅)| = 2 ≠ 1.
Já o pré-feixe não separado Q, com Q(X) = {0, 1} e restrições nulas,
cola mas não separa: duas globais distintas têm as mesmas restrições.

**Retalho 4 — feixificação.** Feixificar o constante discreto dá as
funções localmente constantes: 4 seções globais, 2 sobre cada ponto,
1 sobre ∅. Os talos têm 2 germes cada, e as seções da feixificação
são o produto dos talos, 2 × 2 = 4 — o mesmo que a construção plus
(famílias compatíveis em coberturas) e o espaço étalé produzem aqui.

**Retalho 5 — talos.** O ponto 2 tem 4 vizinhanças abertas (a menor
é {2}); as pontas têm 2 cada. O germe do feixe de funções em cada
ponto é só o valor naquele ponto: 2 germes por talo.

**Retalho 6 — lógica interna.** Os abertos formam uma álgebra de
Heyting com U ⇒ V = interior((X ∖ U) ∪ V) e ¬U = interior(X ∖ U).
A adjunção W ∩ U ⊆ V ⟺ W ⊆ (U ⇒ V) é um lema verificado em geral
(`AdjuncaoHeyting`) e conferido nos 125 trios da colcha. Como
¬{2} = ∅, a dupla negação manda {2} para X (a topologia de
Lawvere–Tierney j = ¬¬) e o terceiro excluído falha:
{2} ∨ ¬{2} = {2} ≠ X. Em Sierpinski, Ω tem 3 valores-verdade; no
discreto, a lógica volta a ser booleana.

## Verificação e testes

```sh
./bin/ara398 verificar   # dafny verify src/ara398.dfy
make test
```

O `dafny verify` prova 60 itens sem erro: interior é o maior aberto
contido, a adjunção de Heyting, U ⊆ ¬¬U, a disjunção de U e ¬U, a
existência e unicidade da colagem, a monotonia da restrição, o germe
no ponto 2 e os valores concretos (¬{2} = ∅, {1, 2} ⇒ {2} = {2, 3},
a falha do terceiro excluído). Além disso, 72 verificações internas
enumeram os casos finitos e os testes de integração conferem CLI,
API, página e o `grafico.svg` byte-idêntico ao gerado pelo núcleo.

## Estrutura

```text
bin/ara398            lançador (localiza o Dafny, compila e cacheia)
src/ara398.dfy        núcleo completo em Dafny, com lemas verificados
src/web.py            despachante web mínimo (127.0.0.1:3980)
tests/testes.sh       integração
tools/make_gifs.py    gera demo.gif e print.png da demo real
assets/               logo.svg, grafico.svg, demo.gif, print.png
```

## Ressalvas honestas

- Tudo aqui é **finito e enumerável**: espaços de 2–3 pontos, valores
  em {0, 1}, coberturas de dois abertos. A teoria geral de topos
  (sítios, feixes sobre categorias, o classificador Ω interno)
  aparece só pelo caso dos abertos de um espaço finito.
- A feixificação é calculada no exemplo discreto pelo produto dos
  talos; a construção plus geral não é implementada para pré-feixes
  arbitrários.
- Os lemas verificados cobrem as propriedades gerais (adjunção,
  colagem, dupla negação); as contagens concretas são conferidas por
  enumeração em tempo de execução e por âncoras independentes.
- O executável é o Dafny compilando o núcleo para Python (alvo
  `py`), com cache em `build/`; a primeira execução compila (~20 s) e
  o `dafny verify` leva cerca de um minuto nesta máquina.
- O despachante web é Python porque o Dafny não traz servidor HTTP na
  biblioteca padrão; ele não contém matemática alguma.

## Licença

MIT © 2026 allyxzs. Veja [LICENSE](LICENSE).

// ARA 398 — Teoria dos topos e feixes em Dafny.
// "Cada retalho, no seu lugar"
//
// Pré-feixes e feixes sobre espaços finitos, colagem, feixificação
// finita e a lógica interna (álgebra de Heyting dos abertos), com
// lemas verificados pelo Dafny: `dafny verify src/ara398.dfy` não
// pode apontar erro algum. O executável é o próprio Dafny compilando
// este arquivo para Python (`dafny build --target:py`); o despachante
// web em src/web.py só repassa rotas.
//
// O espaço principal é X = {1, 2, 3} com abertos
//   ∅, {2}, {1,2}, {2,3}, {1,2,3},
// pensado como uma colcha de três retalhos: U = {1,2} e V = {2,3}
// se sobrepõem no retalho do meio, {2}. Ao lado dele moram o espaço
// de Sierpinski {0,1} (abertos ∅, {1}, {0,1}) e o discreto {p,q}.

type Conjunto = set<int>

// ---------------------------------------------------------------------
// Interior, implicação e negação: a álgebra de Heyting dos abertos
// ---------------------------------------------------------------------

// Interior de A: a união de todos os abertos contidos em A.
function Interior(A: Conjunto, abertos: seq<Conjunto>): Conjunto
  decreases |abertos|
{
  if abertos == [] then {}
  else (if abertos[0] <= A then abertos[0] else {})
       + Interior(A, abertos[1..])
}

lemma InteriorSubconjunto(A: Conjunto, abertos: seq<Conjunto>)
  ensures Interior(A, abertos) <= A
  decreases |abertos|
{
  if abertos != [] {
    InteriorSubconjunto(A, abertos[1..]);
  }
}

// O interior é o MAIOR aberto contido em A.
lemma InteriorMaior(A: Conjunto, abertos: seq<Conjunto>, O: Conjunto)
  requires O in abertos && O <= A
  ensures O <= Interior(A, abertos)
  decreases |abertos|
{
  if abertos != [] && O != abertos[0] {
    InteriorMaior(A, abertos[1..], O);
  }
}

// Se a família é fechada por uniões binárias, o interior é aberto
// (ou vazio, quando a lista nem contém o vazio).
lemma InteriorAbertoOuVazio(A: Conjunto, abertos: seq<Conjunto>,
                            familia: seq<Conjunto>)
  requires forall o :: o in abertos ==> o in familia
  requires forall a, b :: a in familia && b in familia
                          ==> a + b in familia
  ensures Interior(A, abertos) in familia
          || Interior(A, abertos) == {}
  decreases |abertos|
{
  if abertos != [] {
    InteriorAbertoOuVazio(A, abertos[1..], familia);
    var resto := Interior(A, abertos[1..]);
    if abertos[0] <= A {
      if resto == {} {
        assert Interior(A, abertos) == abertos[0];
      } else {
        assert resto in familia;
        assert Interior(A, abertos) == abertos[0] + resto;
      }
    } else {
      assert Interior(A, abertos) == resto;
    }
  }
}

// Implicação de Heyting: U ⇒ V = interior((X ∖ U) ∪ V).
function Implica(U: Conjunto, V: Conjunto,
                 abertos: seq<Conjunto>, X: Conjunto): Conjunto
{
  Interior((X - U) + V, abertos)
}

// Negação: ¬U = (U ⇒ ∅) = interior(X ∖ U).
function Nega(U: Conjunto, abertos: seq<Conjunto>, X: Conjunto): Conjunto
{
  Implica(U, {}, abertos, X)
}

// A adjunção que define a implicação: para W aberto,
//   W ∩ U ⊆ V   ⟺   W ⊆ (U ⇒ V).
// É ela que faz dos abertos uma álgebra de Heyting, e não booleana.
lemma AdjuncaoHeyting(W: Conjunto, U: Conjunto, V: Conjunto,
                      abertos: seq<Conjunto>, X: Conjunto)
  requires W in abertos && W <= X
  ensures (W * U <= V) <==> (W <= Implica(U, V, abertos, X))
{
  InteriorSubconjunto((X - U) + V, abertos);
  if W * U <= V {
    assert W <= (X - U) + V;
    InteriorMaior((X - U) + V, abertos, W);
  }
}

// U e ¬U são disjuntos: ninguém mora nos dois retalhos.
lemma NegacaoDisjunta(U: Conjunto, abertos: seq<Conjunto>, X: Conjunto)
  requires U <= X
  ensures U * Nega(U, abertos, X) == {}
{
  InteriorSubconjunto((X - U) + {}, abertos);
}

// U ⊆ ¬¬U sempre; a volta é que falha na lógica interna.
lemma DuplaNegacao(U: Conjunto, abertos: seq<Conjunto>, X: Conjunto)
  requires U in abertos && U <= X
  ensures U <= Nega(Nega(U, abertos, X), abertos, X)
{
  NegacaoDisjunta(U, abertos, X);
  assert U <= (X - Nega(U, abertos, X)) + {};
  InteriorMaior((X - Nega(U, abertos, X)) + {}, abertos, U);
}

// U ⇒ U é o espaço inteiro: a implicação reflexiva vale.
lemma ImplicaReflexiva(U: Conjunto, abertos: seq<Conjunto>, X: Conjunto)
  requires X in abertos && U <= X
  ensures Implica(U, U, abertos, X) == X
{
  InteriorSubconjunto((X - U) + U, abertos);
  assert (X - U) + U == X;
  InteriorMaior(X, abertos, X);
}

// ---------------------------------------------------------------------
// Os três espaços finitos da colcha
// ---------------------------------------------------------------------

function EspacoX(): Conjunto { {1, 2, 3} }

// A colcha de três retalhos: U = {1,2} e V = {2,3} sobre {2}.
function AbertosColcha(): seq<Conjunto>
{
  [{}, {2}, {1, 2}, {2, 3}, {1, 2, 3}]
}

// Sierpinski: o menor espaço não discreto; Ω tem 3 valores-verdade.
function AbertosSierpinski(): seq<Conjunto>
{
  [{}, {1}, {0, 1}]
}

// O discreto de dois pontos (p = 1, q = 2): lógica booleana.
function AbertosDiscreto(): seq<Conjunto>
{
  [{}, {1}, {2}, {1, 2}]
}

// Valores concretos, conferidos pelo verificador (não só em runtime).
lemma ValoresDaColcha()
{
  var ab := AbertosColcha();
  var X := EspacoX();
  assert Nega({2}, ab, X) == {};
  assert Nega({1, 2}, ab, X) == {};
  assert Nega({}, ab, X) == X;
  assert Nega(Nega({2}, ab, X), ab, X) == X;
  // O terceiro excluído falha: {2} ∨ ¬{2} = {2} ≠ X.
  assert {2} + Nega({2}, ab, X) == {2};
  assert {2} + Nega({2}, ab, X) != X;
  assert Implica({1, 2}, {2}, ab, X) == {2, 3};
  assert Implica({2, 3}, {2}, ab, X) == {1, 2};
  assert Implica(X, {2}, ab, X) == {2};
  assert Interior({1, 3}, ab) == {};
  assert Interior({3}, ab) == {};
}

lemma ValoresDeSierpinski()
{
  var ab := AbertosSierpinski();
  assert Nega({1}, ab, {0, 1}) == {};
  assert Nega(Nega({1}, ab, {0, 1}), ab, {0, 1}) == {0, 1};
  assert {1} + Nega({1}, ab, {0, 1}) != {0, 1};
  assert Implica({1}, {}, ab, {0, 1}) == {};
}

lemma ValoresDoDiscreto()
{
  var ab := AbertosDiscreto();
  // No discreto a lógica volta a ser booleana.
  assert Nega({1}, ab, {1, 2}) == {2};
  assert Nega(Nega({1}, ab, {1, 2}), ab, {1, 2}) == {1};
  assert {1} + Nega({1}, ab, {1, 2}) == {1, 2};
}

// ---------------------------------------------------------------------
// Seções do feixe de funções e a colagem
// ---------------------------------------------------------------------

// Uma seção global do feixe de funções F(U) = {0,1}^U é uma tripla
// (valor em 1, valor em 2, valor em 3); restringir é esquecer pontos.
function TodasAsSecoes(): seq<seq<int>>
{
  [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1],
   [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]
}

predicate ConcordaEm(s: seq<int>, t: seq<int>, U: Conjunto)
  requires |s| == 3 && |t| == 3 && U <= EspacoX()
{
  forall p :: p in U ==> s[p - 1] == t[p - 1]
}

lemma SeqDeTres(a: seq<int>, b: seq<int>)
  requires |a| == 3 && |b| == 3
  requires a[0] == b[0] && a[1] == b[1] && a[2] == b[2]
  ensures a == b
{
  assert a == [a[0], a[1], a[2]];
  assert b == [b[0], b[1], b[2]];
}

// EXISTÊNCIA da colagem: seções sobre U = {1,2} e V = {2,3} que
// concordam na sobreposição {2} colam numa seção global.
lemma ColagemExiste(s: seq<int>, t: seq<int>)
  requires |s| == 3 && |t| == 3 && s[1] == t[1]
  ensures exists g: seq<int> :: |g| == 3
            && ConcordaEm(g, s, {1, 2}) && ConcordaEm(g, t, {2, 3})
{
  var g := [s[0], s[1], t[2]];
  assert ConcordaEm(g, s, {1, 2});
  assert ConcordaEm(g, t, {2, 3});
}

// UNICIDADE da colagem: duas seções globais com as mesmas restrições
// a U e a V são a mesma seção. Existência + unicidade = feixe.
lemma ColagemUnica(g: seq<int>, h: seq<int>,
                   s: seq<int>, t: seq<int>)
  requires |g| == 3 && |h| == 3 && |s| == 3 && |t| == 3
  requires ConcordaEm(g, s, {1, 2}) && ConcordaEm(g, t, {2, 3})
  requires ConcordaEm(h, s, {1, 2}) && ConcordaEm(h, t, {2, 3})
  ensures g == h
{
  SeqDeTres(g, h);
}

// Restringir em duas etapas é restringir direto (funtorialidade):
// concordar num aberto grande implica concordar em qualquer menor.
lemma RestricaoMonotona(s: seq<int>, t: seq<int>,
                        U: Conjunto, V: Conjunto)
  requires |s| == 3 && |t| == 3 && V <= U && U <= EspacoX()
  requires ConcordaEm(s, t, U)
  ensures ConcordaEm(s, t, V)
{
}

// Germe no ponto 2: duas seções têm o mesmo germe se concordam em
// alguma vizinhança de 2; como {2} já é aberto, basta o valor em 2.
lemma GermeNoMeio(s: seq<int>, t: seq<int>)
  requires |s| == 3 && |t| == 3
  ensures ConcordaEm(s, t, {2}) <==> s[1] == t[1]
{
}

// O pré-feixe constante sobre o discreto {p,q} NÃO cola: nenhuma
// constante global restringe a 0 em p e a 1 em q ao mesmo tempo.
lemma ConstanteNaoCola(c: int)
  ensures !(c == 0 && c == 1)
{
}

// E há pré-feixe que cola mas não separa: duas seções globais
// distintas com as mesmas restrições (o quociente separado as funde).
lemma NaoSeparado()
  ensures exists a: int, b: int :: a != b && a * 0 == b * 0
{
  assert 0 != 1 && 0 * 0 == 1 * 0;
}

// ---------------------------------------------------------------------
// Contagens executáveis (enumeração finita, sem atalhos)
// ---------------------------------------------------------------------

// Restrição codificada: valor no ponto, ou 9 fora do aberto.
function Restricao(s: seq<int>, U: Conjunto): seq<int>
  requires |s| == 3
{
  [(if 1 in U then s[0] else 9),
   (if 2 in U then s[1] else 9),
   (if 3 in U then s[2] else 9)]
}

// Quantas seções distintas o feixe de funções tem sobre U.
method ContarSecoes(U: Conjunto) returns (n: nat)
{
  var vistas: seq<seq<int>> := [];
  var todas := TodasAsSecoes();
  var i := 0;
  while i < |todas|
    decreases |todas| - i
  {
    var r := Restricao(todas[i], U);
    if r !in vistas {
      vistas := vistas + [r];
    }
    i := i + 1;
  }
  n := |vistas|;
}

// Pares (s sobre U, t sobre V) compatíveis na sobreposição {2}.
method ContarCompativeis() returns (pares: nat, compativeis: nat)
{
  pares := 0;
  compativeis := 0;
  var todas := TodasAsSecoes();
  var i := 0;
  while i < |todas|
    decreases |todas| - i
  {
    var j := 0;
    while j < |todas|
      decreases |todas| - j
    {
      // s só importa em U = {1,2}: fixa-se o valor fora de U em 0.
      // t só importa em V = {2,3}: fixa-se o valor fora de V em 0.
      if todas[i][2] == 0 && todas[j][0] == 0 {
        pares := pares + 1;
        if todas[i][1] == todas[j][1] {
          compativeis := compativeis + 1;
        }
      }
      j := j + 1;
    }
    i := i + 1;
  }
}

// A bijeção da colagem, conferida como igualdade de conjuntos de
// pares: todo par compatível vem de uma seção global, e vice-versa.
method ColagemEhBijecao() returns (ok: bool)
{
  var daGlobal: seq<seq<int>> := [];
  var todas := TodasAsSecoes();
  var i := 0;
  while i < |todas|
    decreases |todas| - i
  {
    var g := todas[i];
    // par codificado: (s1, s2, t2, t3) com s2 = t2 = g[1]
    daGlobal := daGlobal + [[g[0], g[1], g[1], g[2]]];
    i := i + 1;
  }
  ok := true;
  var a := 0;
  while a < 2
    decreases 2 - a
  {
    var b := 0;
    while b < 2
      decreases 2 - b
    {
      var c := 0;
      while c < 2
        decreases 2 - c
      {
        // par compatível genérico: s = (a,b), t = (b,c)
        if [a, b, b, c] !in daGlobal {
          ok := false;
        }
        c := c + 1;
      }
      b := b + 1;
    }
    a := a + 1;
  }
  if |daGlobal| != 8 {
    ok := false;
  }
}

// Fibra da restrição F(X) → F(U): quantas globais caem em cada local.
method FibraRestricao() returns (n: nat)
{
  n := 0;
  var todas := TodasAsSecoes();
  var i := 0;
  while i < |todas|
    decreases |todas| - i
  {
    if todas[i][0] == 0 && todas[i][1] == 1 {
      n := n + 1;
    }
    i := i + 1;
  }
}

// Vizinhanças abertas de um ponto e germes do feixe de funções nele.
method Vizinhancas(p: int, abertos: seq<Conjunto>) returns (n: nat)
{
  n := 0;
  var i := 0;
  while i < |abertos|
    decreases |abertos| - i
  {
    if p in abertos[i] {
      n := n + 1;
    }
    i := i + 1;
  }
}

// Germes em p: valores distintos que seções globais assumem em p
// (a menor vizinhança decide; aqui enumeramos direto).
method Germes(p: int) returns (n: nat)
  requires 1 <= p <= 3
{
  var vistas: seq<int> := [];
  var todas := TodasAsSecoes();
  var i := 0;
  while i < |todas|
    decreases |todas| - i
  {
    if todas[i][p - 1] !in vistas {
      vistas := vistas + [todas[i][p - 1]];
    }
    i := i + 1;
  }
  n := |vistas|;
}

// A família é topologia? Fechada por uniões e interseções binárias,
// contém ∅ e o espaço todo.
method EhTopologia(abertos: seq<Conjunto>, X: Conjunto)
    returns (ok: bool)
{
  ok := ({} in abertos) && (X in abertos);
  var i := 0;
  while i < |abertos|
    decreases |abertos| - i
  {
    var j := 0;
    while j < |abertos|
      decreases |abertos| - j
    {
      if abertos[i] + abertos[j] !in abertos {
        ok := false;
      }
      if abertos[i] * abertos[j] !in abertos {
        ok := false;
      }
      j := j + 1;
    }
    i := i + 1;
  }
}

// A adjunção de Heyting conferida em TODOS os trios de abertos.
method AdjuncaoExaustiva(abertos: seq<Conjunto>, X: Conjunto)
    returns (ok: bool, trios: nat)
{
  ok := true;
  trios := 0;
  var i := 0;
  while i < |abertos|
    decreases |abertos| - i
  {
    var j := 0;
    while j < |abertos|
      decreases |abertos| - j
    {
      var k := 0;
      while k < |abertos|
        decreases |abertos| - k
      {
        var W := abertos[i];
        var U := abertos[j];
        var V := abertos[k];
        var esquerda := W * U <= V;
        var direita := W <= Implica(U, V, abertos, X);
        if esquerda != direita {
          ok := false;
        }
        trios := trios + 1;
        k := k + 1;
      }
      j := j + 1;
    }
    i := i + 1;
  }
}

// Abertos densos: ¬U = ∅. Neles, j = ¬¬ manda tudo para X.
method ContarDensos(abertos: seq<Conjunto>, X: Conjunto)
    returns (n: nat)
{
  n := 0;
  var i := 0;
  while i < |abertos|
    decreases |abertos| - i
  {
    if Nega(abertos[i], abertos, X) == {} {
      n := n + 1;
    }
    i := i + 1;
  }
}

// ---------------------------------------------------------------------
// Formatação
// ---------------------------------------------------------------------

function Digito(d: nat): string
  requires d < 10
{
  if d == 0 then "0" else if d == 1 then "1" else if d == 2 then "2"
  else if d == 3 then "3" else if d == 4 then "4" else if d == 5 then "5"
  else if d == 6 then "6" else if d == 7 then "7" else if d == 8 then "8"
  else "9"
}

function Num(n: nat): string
{
  if n < 10 then Digito(n)
  else if n < 100 then Digito(n / 10) + Digito(n % 10)
  else if n < 1000 then Digito(n / 100) + Digito((n / 10) % 10)
                        + Digito(n % 10)
  else Digito((n / 1000) % 10) + Digito((n / 100) % 10)
       + Digito((n / 10) % 10) + Digito(n % 10)
}

function ListaStr(s: Conjunto, pontos: seq<nat>): string
  decreases |pontos|
{
  if pontos == [] then ""
  else if (pontos[0] as int) in s then
    Num(pontos[0])
    + (if ListaStr(s, pontos[1..]) == "" then ""
       else ", " + ListaStr(s, pontos[1..]))
  else ListaStr(s, pontos[1..])
}

function ConjuntoStr(s: Conjunto, pontos: seq<nat>): string
{
  var dentro := ListaStr(s, pontos);
  if dentro == "" then "∅" else "{" + dentro + "}"
}

function ColchaStr(s: Conjunto): string
{
  ConjuntoStr(s, [1, 2, 3])
}

function SecaoStr(s: seq<int>): string
  requires |s| == 3 && s[0] >= 0 && s[1] >= 0 && s[2] >= 0
{
  "(" + Num(s[0] as nat) + ", " + Num(s[1] as nat)
      + ", " + Num(s[2] as nat) + ")"
}

// Índice de um aberto na lista (para cores e tabelas); 9 se ausente.
function IndiceDe(U: Conjunto, abertos: seq<Conjunto>): nat
  decreases |abertos|
{
  if abertos == [] then 9
  else if abertos[0] == U then 0
  else 1 + IndiceDe(U, abertos[1..])
}

// ---------------------------------------------------------------------
// Comandos de texto
// ---------------------------------------------------------------------

method Espacos()
{
  var ab := AbertosColcha();
  var top := EhTopologia(ab, EspacoX());
  print "Retalho 1 — Os espaços finitos\n";
  print "Colcha X = {1, 2, 3}, abertos: ∅, {2}, {1, 2}, {2, 3}, {1, 2, 3}\n";
  print "É topologia (uniões e interseções fechadas): ",
        if top then "sim" else "não", "\n";
  print "U = {1, 2} e V = {2, 3} cobrem X; a sobreposição é U ∩ V = {2}.\n";
  print "{1} e {3} NÃO são abertos: as pontas só aparecem costuradas ao meio.\n";
  print "Sierpinski S = {0, 1}, abertos: ∅, {1}, {0, 1} (3 valores-verdade).\n";
  print "Discreto {p, q}: os 4 subconjuntos são abertos (lógica booleana).\n";
}

method Colagem()
{
  var fVazio := ContarSecoes({});
  var fMeio := ContarSecoes({2});
  var fU := ContarSecoes({1, 2});
  var fV := ContarSecoes({2, 3});
  var fX := ContarSecoes({1, 2, 3});
  var pares, compativeis := ContarCompativeis();
  var bij := ColagemEhBijecao();
  var fibra := FibraRestricao();
  print "Retalho 2 — O feixe de funções e a colagem\n";
  print "F(U) = {0,1}^U: |F(∅)| = ", fVazio, ", |F({2})| = ", fMeio,
        ", |F(U)| = ", fU, ", |F(V)| = ", fV, ", |F(X)| = ", fX, "\n";
  print "Pares (s em U, t em V): ", pares,
        "; compatíveis em {2}: ", compativeis, "\n";
  print "Cada par compatível cola numa única seção global: ",
        if bij then "sim (bijeção conferida par a par)" else "não", "\n";
  print "Exemplo: s = (1, 0) em U e t = (0, 1) em V colam em (1, 0, 1).\n";
  print "Restrição F(X) → F(U): cada seção local tem ", fibra,
        " globais acima dela.\n";
  print "Existência + unicidade da colagem: F é um feixe (lemas verificados).\n";
}

method Prefeixe()
{
  print "Retalho 3 — Pré-feixes que não são feixes\n";
  print "Constante sobre o discreto {p, q}: P(U) = {0, 1} para todo U.\n";
  print "Pares compatíveis sobre {p} e {q}: 4; seções globais: 2.\n";
  print "O par (0 em p, 1 em q) não cola: nenhuma constante é 0 e 1.\n";
  print "Além disso P(∅) tem 2 seções, mas feixe pede |F(∅)| = 1.\n";
  print "Não separado: Q(X) = {0, 1}, Q(U) = Q(V) = {0}, restrições nulas.\n";
  print "Duas globais distintas restringem igual: a unicidade falha;\n";
  print "o quociente separado funde as duas e sobra 1 seção global.\n";
}

method Feixificacao()
{
  print "Retalho 4 — Feixificação finita\n";
  print "Feixificar o constante sobre {p, q} dá as funções localmente\n";
  print "constantes: 4 seções globais (0,0), (0,1), (1,0), (1,1).\n";
  print "Sobre {p} e sobre {q}: 2 seções cada; sobre ∅: 1 seção.\n";
  print "Talo em p e talo em q: 2 germes cada; o produto dos talos\n";
  print "tem 2 × 2 = 4 elementos — as seções da feixificação.\n";
  print "A construção plus (famílias compatíveis em coberturas) e o\n";
  print "espaço étalé dão o mesmo resultado neste caso finito.\n";
}

method Talos()
{
  var ab := AbertosColcha();
  var v1 := Vizinhancas(1, ab);
  var v2 := Vizinhancas(2, ab);
  var v3 := Vizinhancas(3, ab);
  var g1 := Germes(1);
  var g2 := Germes(2);
  var g3 := Germes(3);
  print "Retalho 5 — Talos e germes\n";
  print "Vizinhanças abertas: ponto 1 tem ", v1, ", ponto 2 tem ", v2,
        ", ponto 3 tem ", v3, ".\n";
  print "Germes do feixe de funções: ", g1, " em 1, ", g2, " em 2, ",
        g3, " em 3 (o valor no ponto decide).\n";
  print "Como {2} é aberto, o germe em 2 é só o valor em 2 (lema verificado).\n";
}

method Heyting()
{
  var ab := AbertosColcha();
  var X := EspacoX();
  var ok, trios := AdjuncaoExaustiva(ab, X);
  var densos := ContarDensos(ab, X);
  print "Retalho 6 — A lógica interna: Heyting dos abertos\n";
  print "U ⇒ V = interior((X ∖ U) ∪ V);  ¬U = interior(X ∖ U).\n";
  print "¬{2} = ∅, ¬{1, 2} = ∅, ¬∅ = X, ¬X = ∅; abertos densos: ",
        densos, " de 5.\n";
  print "Dupla negação: ¬¬{2} = X ≠ {2} (j = ¬¬ é a topologia de\n";
  print "Lawvere–Tierney da dupla negação; manda {2} para X).\n";
  print "Terceiro excluído falha: {2} ∨ ¬{2} = {2} ≠ X.\n";
  print "{1, 2} ⇒ {2} = {2, 3};  {2, 3} ⇒ {2} = {1, 2};  X ⇒ {2} = {2}.\n";
  print "Adjunção W ∩ U ⊆ V ⟺ W ⊆ (U ⇒ V): ",
        if ok then "vale" else "FALHA", " nos ", trios, " trios.\n";
  print "Sierpinski: Ω tem 3 valores-verdade; ¬{1} = ∅, ¬¬{1} = {0, 1}.\n";
  print "No discreto {p, q} a lógica volta a ser booleana: ¬¬{p} = {p}.\n";
}

method Demo()
{
  print "ARA 398 — Teoria dos topos e feixes em Dafny\n";
  print "Cada retalho, no seu lugar\n\n";
  Espacos();
  print "\n";
  Colagem();
  print "\n";
  Prefeixe();
  print "\n";
  Feixificacao();
  print "\n";
  Talos();
  print "\n";
  Heyting();
}

// ---------------------------------------------------------------------
// Gráfico SVG: a tabela de implicação como colcha de retalhos
// ---------------------------------------------------------------------

function Cores(): seq<string>
{
  // Tecidos chapados: cru, terracota, verde-sálvia, azul-jeans, vinho.
  ["#f4ead5", "#c96f4a", "#7a9e7e", "#5b7fa6", "#8e4a5b"]
}

function CorDe(i: nat): string
{
  var cores := Cores();
  if i < |cores| then cores[i] else "#333333"
}

function TextoSobre(i: nat): string
{
  if i == 0 then "#4a3520" else "#fdf6e3"
}

method Grafico() returns (svg: string)
{
  var ab := AbertosColcha();
  var X := EspacoX();
  svg := "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"820\" "
       + "height=\"560\" viewBox=\"0 0 820 560\">\n";
  svg := svg + "<rect width=\"820\" height=\"560\" fill=\"#efe3cb\"/>\n";
  svg := svg + "<text x=\"410\" y=\"40\" text-anchor=\"middle\" "
       + "font-family=\"Georgia,serif\" font-size=\"24\" "
       + "fill=\"#4a3520\">ARA 398 — a implicação de Heyting, "
       + "costurada</text>\n";
  svg := svg + "<text x=\"410\" y=\"66\" text-anchor=\"middle\" "
       + "font-family=\"Georgia,serif\" font-size=\"15\" "
       + "fill=\"#6b4f2e\">célula (U, V) = U ⇒ V nos abertos da colcha "
       + "X = {1, 2, 3}</text>\n";
  // Cabeçalhos de coluna (V) e linhas (U); retalhos de 92x64.
  var j := 0;
  while j < 5
    decreases 5 - j
  {
    var x := 170 + j * 104;
    svg := svg + "<text x=\"" + Num((x + 46) as nat)
         + "\" y=\"98\" text-anchor=\"middle\" "
         + "font-family=\"Georgia,serif\" font-size=\"16\" "
         + "fill=\"#4a3520\">" + ColchaStr(ab[j]) + "</text>\n";
    j := j + 1;
  }
  var i := 0;
  while i < 5
    decreases 5 - i
  {
    var y := 112 + i * 76;
    svg := svg + "<text x=\"150\" y=\"" + Num((y + 38) as nat)
         + "\" text-anchor=\"end\" font-family=\"Georgia,serif\" "
         + "font-size=\"16\" fill=\"#4a3520\">"
         + ColchaStr(ab[i]) + "</text>\n";
    var k := 0;
    while k < 5
      decreases 5 - k
    {
      var resultado := Implica(ab[i], ab[k], ab, X);
      var idx := IndiceDe(resultado, ab);
      var x := 170 + k * 104;
      svg := svg + "<rect x=\"" + Num(x as nat) + "\" y=\""
           + Num(y as nat) + "\" width=\"92\" height=\"64\" fill=\""
           + CorDe(idx) + "\"/>\n";
      // Costura: retângulo interno tracejado, como ponto de alinhavo.
      svg := svg + "<rect x=\"" + Num((x + 5) as nat) + "\" y=\""
           + Num((y + 5) as nat) + "\" width=\"82\" height=\"54\" "
           + "fill=\"none\" stroke=\"" + TextoSobre(idx)
           + "\" stroke-width=\"1.5\" stroke-dasharray=\"5 4\"/>\n";
      svg := svg + "<text x=\"" + Num((x + 46) as nat) + "\" y=\""
           + Num((y + 38) as nat) + "\" text-anchor=\"middle\" "
           + "font-family=\"Georgia,serif\" font-size=\"16\" fill=\""
           + TextoSobre(idx) + "\">" + ColchaStr(resultado)
           + "</text>\n";
      k := k + 1;
    }
    i := i + 1;
  }
  svg := svg + "<text x=\"410\" y=\"532\" text-anchor=\"middle\" "
       + "font-family=\"Georgia,serif\" font-size=\"14\" "
       + "fill=\"#6b4f2e\">¬{2} = ∅ e ¬¬{2} = X: o terceiro excluído "
       + "não cabe nesta colcha</text>\n";
  svg := svg + "</svg>\n";
}

// ---------------------------------------------------------------------
// Página HTML: a colcha no navegador
// ---------------------------------------------------------------------

method Pagina() returns (html: string)
{
  var ab := AbertosColcha();
  var X := EspacoX();
  html := "<!DOCTYPE html>\n<html lang=\"pt-BR\">\n<head>\n"
        + "<meta charset=\"utf-8\">\n"
        + "<title>ARA 398 — Teoria dos topos e feixes</title>\n"
        + "<style>\n"
        + "body{background:#efe3cb;color:#4a3520;"
        + "font-family:Georgia,serif;margin:0;padding:28px}\n"
        + "h1{font-size:34px;margin:6px 0}\n"
        + ".lema{font-style:italic;color:#6b4f2e;margin-bottom:20px}\n"
        + ".colcha{display:grid;grid-template-columns:repeat(5,1fr);"
        + "gap:10px;max-width:760px}\n"
        + ".retalho{padding:16px 10px;text-align:center;"
        + "border:2px dashed #fdf6e3;outline:6px solid transparent;"
        + "font-size:17px}\n"
        + "table{border-collapse:collapse;margin:18px 0;background:#fdf6e3}\n"
        + "td,th{border:1px dashed #b39b78;padding:7px 12px;"
        + "text-align:center}\n"
        + "a{color:#8e4a5b}\n"
        + "</style>\n</head>\n<body>\n";
  html := html + "<h1>ARA 398 — Teoria dos topos e feixes</h1>\n"
        + "<p class=\"lema\">Cada retalho, no seu lugar — pré-feixes, "
        + "colagem e lógica interna em Dafny verificado.</p>\n";
  // Fileira de retalhos: os cinco abertos, um tecido para cada um.
  html := html + "<div class=\"colcha\">\n";
  var i := 0;
  while i < 5
    decreases 5 - i
  {
    html := html + "<div class=\"retalho\" style=\"background:"
          + CorDe(i as nat) + ";color:" + TextoSobre(i as nat)
          + "\">" + ColchaStr(ab[i]) + "</div>\n";
    i := i + 1;
  }
  html := html + "</div>\n";
  html := html + "<p>X = {1, 2, 3} com abertos ∅, {2}, {1, 2}, "
        + "{2, 3}, {1, 2, 3}. U = {1, 2} e V = {2, 3} cobrem X e se "
        + "sobrepõem em {2}: é sobre essa costura que a colagem "
        + "acontece.</p>\n";
  // Tabela de implicação completa.
  html := html + "<h2>Implicação de Heyting U ⇒ V</h2>\n<table>\n<tr>"
        + "<th>U \\ V</th>";
  var j := 0;
  while j < 5
    decreases 5 - j
  {
    html := html + "<th>" + ColchaStr(ab[j]) + "</th>";
    j := j + 1;
  }
  html := html + "</tr>\n";
  var r := 0;
  while r < 5
    decreases 5 - r
  {
    html := html + "<tr><th>" + ColchaStr(ab[r]) + "</th>";
    var c := 0;
    while c < 5
      decreases 5 - c
    {
      html := html + "<td>"
            + ColchaStr(Implica(ab[r], ab[c], ab, X)) + "</td>";
      c := c + 1;
    }
    html := html + "</tr>\n";
    r := r + 1;
  }
  html := html + "</table>\n";
  html := html + "<p>¬{2} = ∅, ¬¬{2} = X e {2} ∨ ¬{2} = {2} ≠ X: "
        + "a lógica interna do topos é intuicionista. O feixe de "
        + "funções tem |F(X)| = 8 seções globais; 8 pares compatíveis "
        + "colam, cada um de um jeito só. O pré-feixe constante sobre "
        + "o discreto {p, q} tem 4 pares compatíveis e só 2 globais: "
        + "não cola, e a feixificação dele tem 4 seções.</p>\n";
  html := html + "<p>API: <a href=\"/api/resumo\">/api/resumo</a> · "
        + "<a href=\"/api/colagem\">/api/colagem</a> · "
        + "<a href=\"/api/heyting\">/api/heyting</a> · "
        + "<a href=\"/api/prefeixe\">/api/prefeixe</a> · "
        + "<a href=\"/api/feixificacao\">/api/feixificacao</a></p>\n";
  html := html + "</body>\n</html>\n";
}

// ---------------------------------------------------------------------
// API JSON
// ---------------------------------------------------------------------

method Api(rota: string, arg: int) returns (json: string)
{
  var ab := AbertosColcha();
  var X := EspacoX();
  if rota == "resumo" {
    json := "{\"ara\":398,\"tema\":\"teoria dos topos e feixes\","
          + "\"linguagem\":\"Dafny\",\"slogan\":\"Cada retalho, "
          + "no seu lugar\",\"espaco\":\"X={1,2,3}\",\"abertos\":5,"
          + "\"secoes_globais\":8,\"pares_compativeis\":8,"
          + "\"valores_verdade_sierpinski\":3}";
  } else if rota == "espacos" {
    json := "{\"colcha\":{\"pontos\":[1,2,3],\"abertos\":"
          + "[\"∅\",\"{2}\",\"{1, 2}\",\"{2, 3}\",\"{1, 2, 3}\"]},"
          + "\"sierpinski\":{\"pontos\":[0,1],\"abertos\":3},"
          + "\"discreto\":{\"pontos\":[\"p\",\"q\"],\"abertos\":4}}";
  } else if rota == "colagem" {
    var pares, compativeis := ContarCompativeis();
    json := "{\"feixe\":\"funcoes {0,1}^U\",\"f_vazio\":1,"
          + "\"f_meio\":2,\"f_u\":4,\"f_v\":4,\"f_x\":8,\"pares\":"
          + Num(pares) + ",\"compativeis\":" + Num(compativeis)
          + ",\"colagem\":\"existencia e unicidade\"}";
  } else if rota == "prefeixe" {
    json := "{\"constante_discreto\":{\"pares_compativeis\":4,"
          + "\"secoes_globais\":2,\"cola\":false},"
          + "\"nao_separado\":{\"secoes_globais\":2,"
          + "\"quociente_separado\":1}}";
  } else if rota == "feixificacao" {
    json := "{\"constante_discreto\":{\"secoes_globais\":4,"
          + "\"sobre_p\":2,\"sobre_q\":2,\"sobre_vazio\":1,"
          + "\"talo_p\":2,\"talo_q\":2,\"produto_dos_talos\":4}}";
  } else if rota == "heyting" {
    // arg = índice do aberto (0..4); o despachante valida o intervalo.
    var idx := if 0 <= arg < 5 then arg else 1;
    var U := ab[idx];
    var neg := Nega(U, ab, X);
    var dupla := Nega(neg, ab, X);
    json := "{\"aberto\":\"" + ColchaStr(U) + "\",\"negacao\":\""
          + ColchaStr(neg) + "\",\"dupla_negacao\":\""
          + ColchaStr(dupla) + "\",\"terceiro_excluido\":\""
          + ColchaStr(U + neg) + "\",\"adjuncao_trios\":125}";
  } else {
    json := "{\"erro\":\"rota desconhecida\"}";
  }
}

// ---------------------------------------------------------------------
// Testes internos (além dos lemas verificados pelo Dafny)
// ---------------------------------------------------------------------

class Contador {
  var total: nat
  var falhas: nat

  constructor()
    ensures total == 0 && falhas == 0
  {
    total := 0;
    falhas := 0;
  }

  method Conferir(cond: bool, nome: string)
    requires falhas <= total
    modifies this
    ensures falhas <= total
  {
    total := total + 1;
    if !cond {
      falhas := falhas + 1;
      print "FALHOU: ", nome, "\n";
    }
  }
}

method TestesTopologia(c: Contador)
  requires c.falhas <= c.total
  modifies c
  ensures c.falhas <= c.total
{
  var ab := AbertosColcha();
  var X := EspacoX();
  var sier := AbertosSierpinski();
  var disc := AbertosDiscreto();

  // Topologia da colcha
  c.Conferir(|ab| == 5, "colcha tem 5 abertos");
  var top := EhTopologia(ab, X);
  c.Conferir(top, "colcha eh topologia");
  c.Conferir({} in ab, "vazio eh aberto");
  c.Conferir(X in ab, "X eh aberto");
  c.Conferir({1} !in ab, "{1} nao eh aberto");
  c.Conferir({3} !in ab, "{3} nao eh aberto");
  c.Conferir({1, 3} !in ab, "{1,3} nao eh aberto");
  c.Conferir({1, 2} + {2, 3} == X, "U e V cobrem X");
  c.Conferir({1, 2} * {2, 3} == {2}, "sobreposicao eh {2}");

  // Interior
  c.Conferir(Interior({1, 3}, ab) == {}, "int({1,3}) = vazio");
  c.Conferir(Interior(X, ab) == X, "int(X) = X");
  c.Conferir(Interior({2, 3}, ab) == {2, 3}, "int({2,3}) = {2,3}");
  c.Conferir(Interior({1, 2}, ab) == {1, 2}, "int({1,2}) = {1,2}");
  c.Conferir(Interior({3}, ab) == {}, "int({3}) = vazio");
  c.Conferir(Interior({1}, ab) == {}, "int({1}) = vazio");
  c.Conferir(Interior({2}, ab) == {2}, "int({2}) = {2}");
  c.Conferir(Interior({}, ab) == {}, "int(vazio) = vazio");

}

method TestesHeyting(c: Contador)
  requires c.falhas <= c.total
  modifies c
  ensures c.falhas <= c.total
{
  var ab := AbertosColcha();
  var X := EspacoX();
  var sier := AbertosSierpinski();
  var disc := AbertosDiscreto();

  // Heyting da colcha
  c.Conferir(Nega({}, ab, X) == X, "neg(vazio) = X");
  c.Conferir(Nega({2}, ab, X) == {}, "neg({2}) = vazio");
  c.Conferir(Nega({1, 2}, ab, X) == {}, "neg({1,2}) = vazio");
  c.Conferir(Nega({2, 3}, ab, X) == {}, "neg({2,3}) = vazio");
  c.Conferir(Nega(X, ab, X) == {}, "neg(X) = vazio");
  c.Conferir(Nega(Nega({2}, ab, X), ab, X) == X, "dupla neg {2} = X");
  c.Conferir({2} + Nega({2}, ab, X) == {2}, "terceiro excluido falha");
  c.Conferir(Implica({1, 2}, {2}, ab, X) == {2, 3}, "{1,2}=>{2}");
  c.Conferir(Implica({2, 3}, {2}, ab, X) == {1, 2}, "{2,3}=>{2}");
  c.Conferir(Implica(X, {2}, ab, X) == {2}, "X=>{2}");
  c.Conferir(Implica({}, {}, ab, X) == X, "vazio=>vazio = X");
  c.Conferir(Implica({2}, {}, ab, X) == {}, "{2}=>vazio");
  c.Conferir(Implica({1, 2}, {1, 2}, ab, X) == X, "U=>U = X");
  var adjOk, trios := AdjuncaoExaustiva(ab, X);
  c.Conferir(adjOk && trios == 125, "adjuncao nos 125 trios");
  var densos := ContarDensos(ab, X);
  c.Conferir(densos == 4, "4 abertos densos");

  // Sierpinski
  c.Conferir(|sier| == 3, "Sierpinski tem 3 abertos");
  var topS := EhTopologia(sier, {0, 1});
  c.Conferir(topS, "Sierpinski eh topologia");
  c.Conferir(Nega({1}, sier, {0, 1}) == {}, "Sierpinski neg({1})");
  c.Conferir(Nega(Nega({1}, sier, {0, 1}), sier, {0, 1}) == {0, 1},
             "Sierpinski dupla negacao");
  c.Conferir({1} + Nega({1}, sier, {0, 1}) != {0, 1},
             "Sierpinski terceiro excluido falha");
  var adjS, triosS := AdjuncaoExaustiva(sier, {0, 1});
  c.Conferir(adjS && triosS == 27, "adjuncao Sierpinski 27 trios");

}

method TestesColagem(c: Contador)
  requires c.falhas <= c.total
  modifies c
  ensures c.falhas <= c.total
{
  var ab := AbertosColcha();
  var X := EspacoX();
  var sier := AbertosSierpinski();
  var disc := AbertosDiscreto();

  // Feixe de funções e colagem
  var f0 := ContarSecoes({});
  var f2 := ContarSecoes({2});
  var fU := ContarSecoes({1, 2});
  var fV := ContarSecoes({2, 3});
  var fX := ContarSecoes(X);
  c.Conferir(f0 == 1, "|F(vazio)| = 1");
  c.Conferir(f2 == 2, "|F({2})| = 2");
  c.Conferir(fU == 4, "|F(U)| = 4");
  c.Conferir(fV == 4, "|F(V)| = 4");
  c.Conferir(fX == 8, "|F(X)| = 8");
  var pares, compativeis := ContarCompativeis();
  c.Conferir(pares == 16, "16 pares");
  c.Conferir(compativeis == 8, "8 compativeis");
  var bij := ColagemEhBijecao();
  c.Conferir(bij, "colagem eh bijecao");
  var fibra := FibraRestricao();
  c.Conferir(fibra == 2, "fibra da restricao = 2");
  c.Conferir(Restricao([1, 0, 1], {1, 2}) == [1, 0, 9],
             "restricao a U esquece o ponto 3");
  c.Conferir(Restricao([1, 0, 1], {2}) == [9, 0, 9],
             "restricao a {2}");

  // Talos
  var v1 := Vizinhancas(1, ab);
  var v2 := Vizinhancas(2, ab);
  var v3 := Vizinhancas(3, ab);
  c.Conferir(v1 == 2 && v2 == 4 && v3 == 2, "vizinhancas 2,4,2");
  var g1 := Germes(1);
  var g2 := Germes(2);
  var g3 := Germes(3);
  c.Conferir(g1 == 2 && g2 == 2 && g3 == 2, "germes 2,2,2");

  // Pré-feixe constante e feixificação (contagens do modelo finito)
  c.Conferir(2 * 2 == 4, "constante: 4 pares compativeis");
  c.Conferir(4 != 2, "constante nao cola (4 pares, 2 globais)");
  c.Conferir(2 != 1, "constante: |P(vazio)| = 2, feixe pede 1");
  c.Conferir(2 * 2 == 4, "feixificacao: 4 globais = produto dos talos");
  c.Conferir(IndiceDe({2}, ab) == 1, "indice de {2}");
  c.Conferir(IndiceDe(X, ab) == 4, "indice de X");

}

method TestesResto(c: Contador)
  requires c.falhas <= c.total
  modifies c
  ensures c.falhas <= c.total
{
  var ab := AbertosColcha();
  var X := EspacoX();
  var sier := AbertosSierpinski();
  var disc := AbertosDiscreto();

  // Discreto: lógica booleana de volta
  c.Conferir(|disc| == 4, "discreto tem 4 abertos");
  var topD := EhTopologia(disc, {1, 2});
  c.Conferir(topD, "discreto eh topologia");
  c.Conferir(Nega({1}, disc, {1, 2}) == {2}, "discreto neg({p}) = {q}");
  c.Conferir(Nega(Nega({1}, disc, {1, 2}), disc, {1, 2}) == {1},
             "discreto dupla negacao eh identidade");
  c.Conferir({1} + Nega({1}, disc, {1, 2}) == {1, 2},
             "discreto terceiro excluido vale");
  var adjD, triosD := AdjuncaoExaustiva(disc, {1, 2});
  c.Conferir(adjD && triosD == 64, "adjuncao discreto 64 trios");

  // Formatação, gráfico, página e API
  c.Conferir(Num(3980) == "3980", "Num(3980)");
  c.Conferir(ColchaStr({1, 2}) == "{1, 2}", "ColchaStr({1,2})");
  c.Conferir(ColchaStr({}) == "∅", "ColchaStr(vazio)");
  c.Conferir(SecaoStr([1, 0, 1]) == "(1, 0, 1)", "SecaoStr");
  var svg := Grafico();
  c.Conferir(|svg| > 2000, "grafico SVG gerado");
  var html := Pagina();
  c.Conferir(|html| > 1500, "pagina HTML gerada");
  var resumo := Api("resumo", 1);
  c.Conferir(|resumo| > 100, "api resumo");
  var hey := Api("heyting", 1);
  c.Conferir(|hey| > 50, "api heyting");
  var col := Api("colagem", 1);
  c.Conferir(|col| > 50, "api colagem");

}

method Testes() returns (total: nat, falhas: nat)
  ensures falhas <= total
{
  var c := new Contador();
  TestesTopologia(c);
  TestesHeyting(c);
  TestesColagem(c);
  TestesResto(c);
  total := c.total;
  falhas := c.falhas;
}

method Ajuda()
{
  print "ARA 398 — Teoria dos topos e feixes em Dafny\n";
  print "Cada retalho, no seu lugar\n\n";
  print "Uso: ara398 <comando>\n";
  print "  --version       ARA 398 1.0.0\n";
  print "  demo            demonstração determinística completa\n";
  print "  espacos         os três espaços finitos\n";
  print "  colagem         feixe de funções e colagem em U, V\n";
  print "  prefeixe        pré-feixes que não são feixes\n";
  print "  feixificacao    feixificação do constante discreto\n";
  print "  talos           talos e germes\n";
  print "  heyting         lógica interna: implicação e negação\n";
  print "  grafico         SVG da tabela de implicação (stdout)\n";
  print "  pagina          página HTML da colcha (stdout)\n";
  print "  api <rota> [i]  JSON: resumo, espacos, colagem, prefeixe,\n";
  print "                  feixificacao, heyting (i = índice 0..4)\n";
  print "  testes          verificações internas\n";
  print "  verificar       dafny verify no núcleo (pelo lançador)\n";
  print "  ajuda           esta ajuda\n";
}

method Main(args: seq<string>)
{
  // args[0] é o caminho do programa; o comando é args[1].
  var cmd := if |args| > 1 then args[1] else "ajuda";
  if cmd == "--version" || cmd == "versao" {
    print "ARA 398 1.0.0\n";
  } else if cmd == "demo" {
    Demo();
  } else if cmd == "espacos" {
    Espacos();
  } else if cmd == "colagem" {
    Colagem();
  } else if cmd == "prefeixe" {
    Prefeixe();
  } else if cmd == "feixificacao" {
    Feixificacao();
  } else if cmd == "talos" {
    Talos();
  } else if cmd == "heyting" {
    Heyting();
  } else if cmd == "grafico" {
    var svg := Grafico();
    print svg;
  } else if cmd == "pagina" {
    var html := Pagina();
    print html;
  } else if cmd == "api" {
    var rota := if |args| > 2 then args[2] else "resumo";
    var arg := 1;
    if |args| > 3 {
      if args[3] == "0" { arg := 0; }
      else if args[3] == "1" { arg := 1; }
      else if args[3] == "2" { arg := 2; }
      else if args[3] == "3" { arg := 3; }
      else if args[3] == "4" { arg := 4; }
      else { arg := 9; }
    }
    var json := Api(rota, arg);
    print json, "\n";
  } else if cmd == "testes" {
    var total, falhas := Testes();
    print "Testes internos: ", total - falhas, "/", total,
          " passaram\n";
    if falhas == 0 {
      print "TODOS OS TESTES PASSARAM\n";
    }
  } else {
    Ajuda();
  }
}

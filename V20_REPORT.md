# Relatório v20 — fechamento da completude com unificadores mais gerais

## Resultado

Foi fechado o teorema de completude refutacional do cálculo formalizado,
com a exigência de unificadores mais gerais em todas as expansões e
contrações. O ponto de entrada final é:

`MSEL.Completeness.refutable_iff_unsatisfiable`.

Sua afirmação é: para uma família `Γ` de premissas em `Thesis.Source`,
universalmente fechadas, inicialmente sem marcas e já preparadas em NNF,

`Thesis.MGU.Proof Γ Source.falsum ↔ MSEL.Completeness.Unsatisfiable Γ`.

`Unsatisfiable` quantifica sobre interpretações em domínios não vazios.
A afirmação é polimórfica em universos, na linguagem e semântica do projeto.
O sentido de corretude vale também para domínios de universo arbitrário,
por `refutation_excludes_model`. Para a completude, o domínio de termos
fornece o caso necessário, sem exigir constantes na assinatura.

Os resultados `first_order_refutation` e `first_order_deduction` produzem,
respectivamente, uma prova na relação restrita a MGUs e uma sequência finita
de passos nas regras originais, na forma da Definição 4.7.

NÃO permanecem parâmetros externos de compacidade, existência de MGUs,
completude da resolução ou correspondência do MSEL. A condição `InputNNF`
delimita a classe de entradas após a preparação clássica; a hipótese de
ausência de modelo é a hipótese semântica normal de um teorema de completude.

## Resultados clássicos e contribuição específica

Renomeação, composição de substituições, compacidade e existência de MGUs
são resultados clássicos. Não são novidades matemáticas do MSEL. O trabalho
nesta versão fornece a integração formal necessária para que o núcleo Lean
verifique a montagem completa sem argumentos clássicos deixados em aberto.

A compacidade é reutilizada da Mathlib, como na v19. Os módulos já verificados
de renomeação, composição e fatoração são reutilizados sem alterações.

Não foi localizada, na biblioteca compatível examinada, uma declaração de
existência geral de MGUs diretamente aplicável à representação de termos
do projeto. Por isso foi adaptada a demonstração clássica por desacordo e
eliminação de variáveis. Essa adaptação é infraestrutura de unificação;
a contribuição específica do MSEL continua sendo o levantamento global
pelas regras originais, com marcas e escopos, formalizado anteriormente.

## A última dependência clássica fornecida

`MSEL_Classical_Unification_Support.lean` contém:

- Um peso finito de termos e listas de termos.
- A verificação de ocorrência: uma variável não pode ser igual, por uma
  substituição sobre termos finitos, a um termo diferente que a contenha.
- A descrição do suporte de variáveis após substituição.
- A identificação de um desacordo variável/termo forçado por TODO unificador
  do problema original, com preservação do suporte.

`MSEL_Classical_MGU_Existence.lean` contém:

- A substituição de ligação da variável ao termo do desacordo.
- A fatoração de qualquer solução anterior por essa ligação.
- A redução estrita da cardinalidade do suporte finito de variáveis.
- Indução bem fundada sobre essa cardinalidade, produzindo um MGU para
  listas arbitrárias unificáveis de termos.
- A conversão do resultado de listas para átomos, conferindo o predicado e
  todos os argumentos.

O teorema final desse módulo é
`MSEL.ClassicalUnification.atom_mgu_existence`, que fornece exatamente
`Thesis.MGU.Existence Func Pred`. Sua fatoração vale sobre TODAS as
variáveis, inclusive as que não estão nos átomos selecionados. Isso permite
substituir a fórmula inteira, seus ramos laterais e metadados ancestrais.

Essa prova não depende de derivabilidade, corretude ou completude do MSEL.
Não usa um oráculo de unificação nem acrescenta o resultado como axioma.
Trata termos finitos, conforme a sintaxe de primeira ordem do projeto.

## Montagem do resultado do MSEL

`MSEL_Completeness.lean` fornece os dois argumentos que a v18 deixava
explícitos e a v19 já havia parcialmente descarregado:

1. Compacidade proposicional: adaptador da Mathlib da v19.
2. Existência geral de MGUs: teorema clássico adaptado na v20.

A montagem reutiliza a cadeia anteriormente demonstrada:

- Ausência de modelo implica insatisfatibilidade da família completa de
  instâncias, pela construção de modelo de termos.
- Compacidade extrai uma família finita insatisfatível.
- A completude proposicional produz uma refutação no cálculo de destino.
- O levantamento global reconstrói uma prova nas regras de origem, com um
  MGU certificado em cada expansão e contração.
- A substituição residual é uniforme no estado inteiro. Cópias frescas,
  marcas, escopos, reduções e simplificações são reconstruídos, sem uma
  regra livre de instanciação acrescentada à origem.
- A refutação certificada é projetada às regras anteriores e convertida
  em uma dedução finita.

`Thesis.MGU.Proof` é a restrição que exige os certificados de MGU;
`MGU.Proof.forget` demonstra sua inclusão nas relações de origem anteriores.
Nenhuma regra foi ampliada nesta versão para tornar a completude trivial.
Todos os 74 módulos anteriores permanecem preservados.

## Testes e auditoria

`MSEL_Completeness_Final_Audit.lean` verifica:

- Existência de MGU em um problema com variável repetida e compartilhamento
  entre argumentos: `P(x,x)` e `P(y,c)`.
- Ausência de unificador finito para `x = f(x)`.
- Ausência de unificador entre constantes com símbolos distintos.
- Uma refutação semântica de primeira ordem a partir de `P(x)` e `¬P(f(x))`,
  agora na relação RESTRITA a MGUs, sem fornecer compacidade, existência de
  MGUs ou uma refutação ground como premissas.
- Obtenção da dedução finita original a partir da prova restrita.
- As assinaturas finais, mostrando apenas a classe sintática de entrada e
  a condição semântica de ausência de modelo.
- Os axiomas dos oito teoremas principais e exemplos.

Lean 4.35.0; compilação Windows e Linux e `lake check` Linux. Registros e
manifesto em `verification-v20`. Os resultados finais dependem somente dos
axiomas usuais `propext`, `Classical.choice` e `Quot.sound`, ou subconjuntos.
Não há `sorryAx`, axiomas próprios, `sorry`, `admit` ou `native_decide` nos
módulos acrescentados. A verificação de assinaturas, além da lista de axiomas,
confirma que os dois parâmetros clássicos externos foram efetivamente
fornecidos por provas.

## Alcance e itens fora do teorema

A completude certificada é existência de uma refutação finita do cálculo
formalizado após a preparação clássica em NNF, com fechamento universal das
variáveis. A skolemização é anterior às inferências, conforme esclarecido
pelo autor. Não é reintroduzida como uma lacuna matemática do MSEL.

O teorema não certifica a execução do programa Prolog, a justiça de sua
estratégia, poda, limites ou terminação. Também não é uma certificação de
um tradutor completo de qualquer texto/fórmula de entrada para essa NNF.
Esses são problemas de implementação e de preparação, distintos da
completude do cálculo já preparado.

Quanto à redação da tese: a construção certificada usa a transferência
global com ocorrências repetidas e contrações efetivas. Ela não afirma
que uma única inferência não marcada seja sempre igual a um resolvente
previamente fatorado. O parecer anterior sobre esse argumento abreviado
original deve ser mantido para a revisão da redação; não é um contraexemplo
à completude do método agora demonstrada.

## Preservação e entrega

Quatro módulos foram acrescentados. Os 74 módulos da v19 e os 18 módulos
da v9 foram preservados byte a byte. Mathlib permanece na revisão
`56a005855ea17e0b0958f73ec801ae140b0a1679`, compatível com Lean 4.35.0;
o manifesto fixa as demais dependências. A versão do projeto é 0.20.0.

O pacote inclui os fontes, relatório, registros, manifesto e a v19
preservada. As bibliotecas e os arquivos compilados são recuperados pelas
revisões fixadas, conforme as instruções do README. Nenhuma alteração foi
publicada no GitHub.

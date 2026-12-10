# MSEL — versão 1.0 (edição histórica da tese)

**MSEL — Método de Simplificação por Eliminação de Literais**  
Autor original: **Pedro Porfirio Muniz Farias**.

Esta versão 1.0 preserva o **núcleo em inglês, convertido de Arity Prolog para SWI-Prolog/SWISH**, conforme reproduzido no **Apêndice C — “MSEL Core: English Prolog Source”** da tradução inglesa da tese *Theorem Proving Using Simplification by Literal Elimination*, edição de **13 de setembro de 2026**, acompanhada de quatro apêndices.

O código de referência encontra-se em **[`code/`](code/)**, conservando os mesmos caminhos usados nos anexos da tese:

| Arquivo | Função |
| --- | --- |
| [`code/msel.pl`](code/msel.pl) | Núcleo principal, com `include` dos demais módulos |
| [`code/src/formula_store.pl`](code/src/formula_store.pl) | Armazenamento de fórmulas e literais |
| [`code/src/base_initialization.pl`](code/src/base_initialization.pl) | Inicialização e preparação da base |
| [`code/src/skolem.pl`](code/src/skolem.pl) | Substituições e termos de Skolem |
| [`code/msel_swish.pl`](code/msel_swish.pl) | Núcleo consolidado para SWISH |

O diretório `code/` também contém a documentação, os exemplos, os testes do capítulo 4 e a suíte de regressão da **mesma edição histórica**. Esses arquivos auxiliares não fazem parte das quatro listagens do Apêndice C, mas acompanham o pacote-fonte original utilizado para produzi-lo. Nenhum arquivo do núcleo foi modificado para esta publicação.

## Utilização

Em uma instalação do SWI-Prolog, a partir da raiz do repositório:

```sh
cd code
swipl -q -s tests/run_all.pl -g run_all_tests -t halt
```

Ou no interpretador:

```prolog
?- [msel].
?- prove(true, empty_base, 2, Outcome).
% Outcome = proved.
```

Veja o [manual da edição](code/README.md) para criar bases, executar exemplos e interpretar os resultados. **Uma busca limitada sem prova não é evidência de falsidade.** O uso da estratégia de conjunto de suporte pressupõe que a base externa ao suporte seja satisfatível.

## Identificação e proveniência

- **Versão desta publicação:** `1.0`.
- **Fonte:** pacote `MSEL_English_Overleaf.zip`, diretório `code/`, usado na edição inglesa da tese de 13/09/2026.
- **Correspondência com a tese:** o arquivo `source_listings.tex` do pacote original inclui exatamente as quatro fontes acima; o Apêndice C identifica os arquivos como listagens geradas a partir das fontes executáveis.
- **Idioma:** nomes e documentação do código em inglês, tal como no Apêndice C.
- **Escopo:** versão de referência histórica, **anterior às modificações posteriores para leitura de problemas TPTP e outros aprimoramentos**. Estes não foram incorporados à versão 1.0.
- **Código Lean:** mantido separadamente no repositório `MSEL-Lean`; não é parte deste núcleo Prolog.
- **Integridade:** os hashes SHA-256 do pacote constam em [`SOURCE_SHA256SUMS.txt`](SOURCE_SHA256SUMS.txt).

Esta publicação identifica o código da edição da tese. Não equivale a uma certificação formal da implementação ou à comprovação de completude da estratégia de busca.

## Licença e material complementar

O autor aprovou a licença MIT para o software MSEL, incluindo os testes e a documentação técnica associada (ver [LICENSE](LICENSE)). O livro *Automated Reasoning by Literal Elimination: The MSEL Method: Theory, Implementation and Formalization* permanece com direitos autorais reservados, sem prejuízo da licença MIT dos trechos de software nele reproduzidos. Materiais de terceiros conservam seus próprios direitos.

A versão pública independente v20 da formalização Lean, correspondente aos apêndices E e F do livro, está no [ramo lean-v20](https://github.com/pedroporfirio/MSEL/tree/lean-v20), [revisão permanente 6e7e5a3](https://github.com/pedroporfirio/MSEL/tree/6e7e5a3585c0453a635a4c1a582ca47f2f87c66d). O repositório privado de desenvolvimento não foi tornado público. A versão histórica Prolog permanece inalterada; os 32 arquivos de `code/` conservam seus identificadores e hashes originais.

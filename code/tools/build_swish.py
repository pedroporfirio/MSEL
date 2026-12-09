"""Build the SWISH core; examples and tests remain separate."""
from pathlib import Path
import re
root = Path(__file__).resolve().parents[1]
def expand(path):
    source = path.read_text(encoding='utf-8')
    def include(match):
        child = path.parent / match[1]
        name = child.relative_to(root)
        return f'% ===== Begin {name} =====\n' + expand(child) + f'\n% ===== End {name} ====='
    return re.sub(r"^:- include\('([^']+)'\)\.$", include, source, flags=re.M)
header = '''% MSEL: standalone English SWISH core, without examples or tests.
% Conversion of the legacy Arity Prolog implementation.
% Original author: Pedro Porfirio Muniz Farias.
% Accepted precondition: the base outside the set of support is satisfiable.
% Input: input_formula(Number,Base,Formula) facts. See README.md.
% Query with an empty base: prove(true,empty_base,2,Outcome).

'''
(root / 'msel_swish.pl').write_text(header + expand(root / 'msel.pl'), encoding='utf-8')

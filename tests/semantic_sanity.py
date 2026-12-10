"""Finite sanity check for the PROPOSITIONAL semantics of the MSEL lemmas.

Not a Lean compiler and NOT a proof. Run with: python tests/semantic_sanity.py
"""
from itertools import product
from pathlib import Path
from json import dumps

# Formula AST: (lit,sign,atom) | (top,) | (bottom,) | (and|or,f,g)
A = [ ('lit', s, a) for s in (False, True) for a in (0,1) ] + [('top',), ('bottom',)]

def evaluate(f, valuation):
    kind=f[0]
    if kind=='lit': return valuation[f[2]] if f[1] else (not valuation[f[2]])
    if kind=='top': return True
    if kind=='bottom': return False
    if kind=='and': return evaluate(f[1],valuation) and evaluate(f[2],valuation)
    if kind=='or': return evaluate(f[1],valuation) or evaluate(f[2],valuation)
    raise ValueError(f)

# Simplest implement contexts as functions paired with readable key.
contexts=[('hole', lambda f: f)]
for depth in range(2):
    previous=list(contexts)
    for prefix, c in previous:
        for other in A:
            for op in ('and','or'):
                contexts.append((f'{op}L({prefix},{other})', lambda f, c=c,op=op,other=other: (op,c(f),other)))
                contexts.append((f'{op}R({other},{prefix})', lambda f, c=c,op=op,other=other: (op,other,c(f))))
# Limit growth for runtime, include all depth 1 and a sample of depth 2.
contexts = contexts[:80]

valuations=list(product([False,True], repeat=2))
case_count=0
for v0,v1 in valuations:
    valuation=(v0,v1)
    for sign,atom in product([False,True],range(2)):
        host_lit=('lit',sign,atom)
        visitor_lit=('lit',not sign,atom)
        for _,h in contexts:
            for _,v in contexts:
                hh=evaluate(h(host_lit),valuation)
                vv=evaluate(v(visitor_lit),valuation)
                if hh and vv:
                    assert evaluate(h(v(('bottom',))),valuation), (valuation,sign,atom)
                    assert evaluate(h(('and',host_lit,v(('bottom',)))),valuation), (valuation,sign,atom)
                # Marked contraction is an equivalence under the ancestor.
                before=('and',host_lit,v(visitor_lit))
                after=('and',host_lit,v(('bottom',)))
                assert evaluate(before,valuation)==evaluate(after,valuation)
                case_count+=1

# Raw formulas: ('neg', raw), ('impl',raw,raw) and same Boolean literals.
raw=A[:]
raw += [('neg',a) for a in A]
raw += [('impl',a,b) for a,b in product(A,A)]
raw += [('and',a,b) for a,b in product(A,A)]
raw += [('or',a,b) for a,b in product(A,A)]

def raw_eval(f, valuation):
    kind=f[0]
    if kind=='neg':return not raw_eval(f[1],valuation)
    if kind=='impl':return (not raw_eval(f[1],valuation)) or raw_eval(f[2],valuation)
    return evaluate(f,valuation)

def nnf(f, positive=True):
    k=f[0]
    if k=='lit':return ('lit',f[1] if positive else not f[1],f[2])
    if k=='top':return ('top',) if positive else ('bottom',)
    if k=='bottom':return ('bottom',) if positive else ('top',)
    if k=='neg':return nnf(f[1],not positive)
    if k=='impl':return ('or',nnf(f[1],False),nnf(f[2],True)) if positive else ('and',nnf(f[1],True),nnf(f[2],False))
    if k=='and':return ('and',nnf(f[1],True),nnf(f[2],True)) if positive else ('or',nnf(f[1],False),nnf(f[2],False))
    if k=='or':return ('or',nnf(f[1],True),nnf(f[2],True)) if positive else ('and',nnf(f[1],False),nnf(f[2],False))
    raise ValueError(f)

nnf_count=0
for valuation in valuations:
    for f in raw:
        assert evaluate(nnf(f),valuation)==raw_eval(f,valuation)
        assert evaluate(nnf(f,False),valuation)==(not raw_eval(f,valuation))
        nnf_count+=2

res={'passed':True,'context_inference_and_contraction_cases':case_count,
     'raw_nnf_polarity_cases':nnf_count,
     'note':'Finite semantic tests only; not a Lean kernel certification.'}
Path(__file__).with_name('semantic_sanity_results.json').write_text(dumps(res,indent=2)+'\n')
print(dumps(res,indent=2))

"""Exact d=2,3 interacting-generator diagnostics, not a uniform theorem proof."""
from itertools import product, combinations
from pathlib import Path
import hashlib
import json
import sympy as s

if not __debug__:
    raise RuntimeError('Run without -O: exact assertions are required')

Q = s.Matrix([[-357728,295735,1126,60867],
              [160327,-767390,606361,702],
              [194566,238825,-759812,326421],
              [2835,232830,152325,-387990]]) / 383160
u = s.Matrix([-10,-1,2,9])
one = s.ones(4,1)
U = u*u.T/186
F = s.eye(4)-one*one.T/4-U
beta = s.Rational(254,103)
A = (Q-Q.T)/2
S = (Q+Q.T)/2+U+beta*F
C = A*S-S*A
B = s.zeros(4)
for i, rate in enumerate((s.Rational(10,9),s.Rational(11,3),s.Rational(9,7))):
    B[i,i+1] = B[i+1,i] = rate
for i in range(4):
    B[i,i] = -sum(B[i,j] for j in range(4) if j!=i)

def embed(d, terms):
    out = s.ones(1)
    for i in range(d):
        out = s.kronecker_product(out, terms.get(i,s.eye(4)))
    return out

def tensor_generator(cells, eta):
    d = len(cells)
    out = s.zeros(4**d)
    for i, cell in enumerate(cells):
        out += embed(d,{i:cell})
    for i, coupling in enumerate(eta):
        out += coupling*embed(d,{i:cells[i],i+1:cells[i+1]})
    return out

def rates_generator(cells, eta, states):
    d, n = len(cells), len(states)
    index = {x:k for k,x in enumerate(states)}
    out = s.zeros(n)
    for row,x in enumerate(states):
        for i, cell in enumerate(cells):
            bracket = 1
            if i:
                bracket += eta[i-1]*cells[i-1][x[i-1],x[i-1]]
            if i+1<d:
                bracket += eta[i]*cells[i+1][x[i+1],x[i+1]]
            assert bracket>s.Rational(99,100)
            for new in range(4):
                if new!=x[i]:
                    y=list(x); y[i]=new
                    out[row,index[tuple(y)]] += cell[x[i],new]*bracket
        for i,coupling in enumerate(eta):
            for left in range(4):
                for right in range(4):
                    if left!=x[i] and right!=x[i+1]:
                        y=list(x); y[i]=left; y[i+1]=right
                        out[row,index[tuple(y)]] += coupling*cells[i][x[i],left]*cells[i+1][x[i+1],right]
        out[row,row] = -sum(out[row,k] for k in range(n) if k!=row)
    return out

records=[]
for d in (2,3):
    delta=s.Rational(1,1000)
    cells=[]
    for i in range(d):
        h=delta*s.Rational(i+1,d+1)
        cells.append(-U-(beta+h)*F+(1-delta/2)*S+(delta/3)*C+(1-h)*A)
    eta=[s.Rational(1,2000)+s.Rational(i+1,2000*d) for i in range(d-1)]
    assert all(s.Rational(1,2000)<=x<=s.Rational(1,1000) for x in eta)
    states=list(product(range(4),repeat=d))
    G=tensor_generator(cells,eta)
    R=tensor_generator([B]*d,eta)
    assert G==rates_generator(cells,eta,states)
    assert R==rates_generator([B]*d,eta,states)
    assert R==R.T
    n=4**d
    assert G*s.ones(n,1)==s.zeros(n,1) and G.T*s.ones(n,1)==s.zeros(n,1)
    assert all(G[i,j]>=0 and R[i,j]>=0 for i in range(n) for j in range(n) if i!=j)
    for i,cell in enumerate(cells):
        lift=s.Matrix([[1 if x[i]==j else 0 for j in range(4)] for x in states])
        assert G*lift==lift*cell and G.T*lift==lift*cell.T
    slow_modes=0
    for count in range(d+1):
        for active in combinations(range(d),count):
            f=s.Matrix([s.prod(u[x[i]] for i in active) for x in states])
            decay=count-sum(eta[i] for i in range(d-1) if i in active and i+1 in active)
            assert G*f==-decay*f and R*f==-decay*f
            slow_modes+=1
    assert slow_modes==2**d
    assert len({tuple(u[x[i]] for i in range(d)) for x in states})==n
    records.append({'cells':d,'observed_states':n,'shared_tensor_modes_checked':slow_modes,
                    'rate_formula_equals_tensor_generator':True,'coordinate_adjoint_restrictions':True})

receipt={'status':'passed','scope':'Exact d=2,3 fixtures at heterogeneous interior cube parameters; not an all-d or statistical theorem certification',
         'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
         'sympy_version':s.__version__,'records':records}
print(json.dumps(receipt,indent=2))

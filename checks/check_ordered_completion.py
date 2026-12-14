"""Exact rational diagnostics for the ordered-eigenfunction completion lemma; not its proof."""
from pathlib import Path
import hashlib
import json
import sympy as s

if not __debug__:
    raise RuntimeError('Run without -O: assertions are required')

Q = s.Matrix([[-357728,295735,1126,60867],
              [160327,-767390,606361,702],
              [194566,238825,-759812,326421],
              [2835,232830,152325,-387990]]) / 383160
u = s.Matrix([-10,-1,2,9])
one = s.ones(4,1)
Pi = one * one.T / 4
U = u*u.T/186
F = s.eye(4)-Pi-U
beta = s.Rational(254,103)
omega2 = s.Rational(3887,424360)
assert Q*one == s.zeros(4,1) and Q.T*one == s.zeros(4,1)
assert all(Q[i,j]>0 for i in range(4) for j in range(4) if i!=j)
assert Q*u == -u and Q.T*u == -u
assert Q*Q.T != Q.T*Q
assert F*F == F and Q*F == F*Q
assert ((Q+beta*s.eye(4))**2+omega2*s.eye(4))*F == s.zeros(4)
B = s.zeros(4)
prefix = s.Integer(0)
conductances = []
for k in range(3):
    prefix += u[k]/4
    c = -prefix/(u[k+1]-u[k])
    assert c>0
    conductances.append(c)
    B[k,k+1] = B[k+1,k] = 4*c
for i in range(4):
    B[i,i] = -sum(B[i,j] for j in range(4) if j!=i)
assert [4*c for c in conductances] == [s.Rational(10,9), s.Rational(11,3), s.Rational(9,7)]
assert B*u == -u and B*one == s.zeros(4,1) and B==B.T
x = s.Symbol('x')
assert s.expand(Q.charpoly(x).as_expr()-x*(x+1)*((x+beta)**2+omega2)) == 0
gamma = (s.Integer(701)-s.sqrt(158761))/126
Gamma = (s.Integer(701)+s.sqrt(158761))/126
assert s.simplify(B.charpoly(x).as_expr()-x*(x+1)*(x+gamma)*(x+Gamma)) == 0
assert s.simplify(beta-gamma)>0
assert s.simplify(gamma-2)>0
v = s.Matrix([-32,37,34,-39])
z = s.Matrix([0,529,532,s.Rational(9053,7)])
assert (v.T*one)[0]==0 and (v.T*u)[0]==0
slacks = [(u[j]-u[i])*(z[j]-z[i])-(v[j]-v[i])**2
          for i in range(4) for j in range(i+1,4)]
assert slacks == [0,2028,s.Rational(171664,7),0,s.Rational(13068,7),0]
C = s.Rational(42611,17745)
assert (z.T*u)[0]/(v.T*v)[0] == C
assert -(v.T*B*v)[0]/(v.T*v)[0] == C
assert beta-C == s.Rational(118297,1827735)>0

receipt = {'status':'passed','scope':'Exact four-state identities; universal Dirichlet domination is an analytical proof, not a consequence of these checks','script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'beta':str(beta),'gamma_star':str(gamma),'rayleigh_upper':str(C),'slacks':list(map(str,slacks)),'hidden_dimension_approximation_theorem':'not checked','statistical_detection_closure':'not checked'}
print(json.dumps(receipt,indent=2))

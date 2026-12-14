"""Exact diagnostics for an four-parameter family of generators."""
from itertools import product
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
one = s.ones(4, 1)
u = s.Matrix([-10,-1,2,9])
Pi = one*one.T/4
U = u*u.T/186
F = s.eye(4)-Pi-U
beta = s.Rational(254,103)
gamma = (s.Integer(701)-s.sqrt(158761))/126
A = (Q-Q.T)/2
S = (Q+Q.T)/2+U+beta*F
C = A*S-S*A
a2 = -s.trace(A*A)/2
s2 = s.trace(S*S)/2
delta = s.Rational(1,1000)
zero = s.zeros(4)

assert Q == -U-beta*F+S+A
assert A.T == -A and S.T == S and C.T == C
assert a2 == s.Rational(125736,265225)
assert s2 == s.Rational(986453,2121800)
assert a2-s2 == s.Rational(3887,424360)
for X in (F,S,C,A):
    assert X*one == s.zeros(4,1) and X.T*one == s.zeros(4,1)
    assert X*u == s.zeros(4,1) and X.T*u == s.zeros(4,1)
    assert F*X == X and X*F == X
assert s.Matrix.hstack(*[X.reshape(16,1) for X in (F,S,C,A)]).rank() == 4
assert S*S == s2*F and A*A == -a2*F
assert C*C == 4*a2*s2*F
assert S*C+C*S == zero and A*S+S*A == zero and A*C+C*A == zero

entry_bound = min(Q[i,j]-delta*sum(abs(X[i,j]) for X in (F,S,C,A))
                  for i in range(4) for j in range(4) if i != j)
omega_bound = (1-delta)**2*a2-(1+delta)**2*s2-4*delta**2*a2*s2
assert entry_bound == s.Rational(1276299,1644395000)>0
assert omega_bound == s.Rational(4097319615580243,562754405000000000)>0
assert beta-delta == s.Rational(253897,103000)
assert s.simplify(beta-delta-gamma)>0 and s.simplify(gamma-2)>0

for h,k,l,m in product((-delta,delta), repeat=4):
    G = -U-(beta+h)*F+(1+k)*S+l*C+(1+m)*A
    assert G*one == s.zeros(4,1) and G.T*one == s.zeros(4,1)
    assert G*u == -u and G.T*u == -u
    assert all(G[i,j]>=entry_bound for i in range(4) for j in range(4) if i!=j)
    omega2 = (1+m)**2*a2-(1+k)**2*s2-4*l*l*a2*s2
    assert omega2>=omega_bound
    assert ((G+(beta+h)*s.eye(4))**2+omega2*s.eye(4))*F == zero
    assert G*G.T-G.T*G != zero

packet = Path(__file__).resolve().parents[1]
receipt = {
    'status':'passed_exact_finite_diagnostics',
    'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'source_paper_sha256':hashlib.sha256((packet/'paper/main.tex').read_bytes()).hexdigest(),
    'parameter_radius':str(delta),
    'affine_dimension':4,
    'exact_corners_checked':16,
    'a_squared':str(a2),'s_squared':str(s2),
    'uniform_offdiagonal_lower':str(entry_bound),
    'uniform_frequency_squared_lower':str(omega_bound),
    'uniform_fast_damping_lower':str(beta-delta),
}
print(json.dumps(receipt,indent=2))

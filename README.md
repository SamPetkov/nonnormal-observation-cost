# Observation cost in a four-state nonnormal network

[Hexagon 2611.00661v1](https://hexagonmath.org/2611.00661v1) · [Single-column PDF](reading-edition/main.pdf) · [LaTeX source](reading-edition/main.tex)

[Lean proofs](lean/) · [Scope and assumptions](lean/SCOPE.md) · [Axiom checks for 86 declarations](lean/VERIFICATION.md) · [Replay instructions](lean/REPLAY.md)

The question is how many snapshots reveal that a stationary Markov chain is out of equilibrium. A test may choose its next observation time based on the record so far, subject to a minimum delay $\tau$. The false-alarm constraint covers every finite stationary reversible chain seen through deterministic labels, even if its hidden state space is much larger.

The paper constructs a nonnormal four-state chain and a reversible path that share a slow mode. The path's next relaxation rate is

$$
\gamma=\frac{701-\sqrt{158761}}{126}=2.40120444\ldots
$$

For fixed error tolerance between zero and one half, the logarithm of the optimal expected number of sampled transitions, divided by $\tau$, tends to $2\gamma$. The target chain's fast modes decay at the larger rate $\beta=254/103$. The distinction is what makes this example useful.

<!-- mathematical-illustration -->
## Why does a longer wait hide the arrow of time?

Take one snapshot of either four-state system below and every state has the same chance of appearing. Take a second snapshot soon afterwards and you can see a difference. In the first system, going from state 2 to state 3 is more likely than going from 3 to 2. In the reversible system, those two probabilities match. Wait longer and even the differences between the two grids shrink.

How many observations compensate for a long wait? Under Aznagulov’s sampling rules, a test must limit false alarms even on equilibrium systems with hidden states. Petkov constructs a reversible chain that mimics the target’s slowest decay. For this target, the optimal expected number of sampled transitions grows exponentially with the minimum wait. Its growth exponent is twice the reversible chain’s **next** decay rate.

![Two four-by-four grids of ordered state pairs grow nearly identical as the gap between snapshots widens, and the total variation distance falls from about 13.5% to 0.014%.](docs/intuition/motion.gif)

Circle area gives the computed probability of each ordered pair for two specific chains, while the curve measures their separation at one lag at a time.

[Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## Preprint

[Samuil Petkov](https://orcid.org/0009-0009-9889-253X), École normale supérieure, Université PSL, Paris, France. [*Observation cost of nonequilibrium in nonnormal networks: a matched exponent for an explicit four-state generator*](https://hexagonmath.org/2611.00661v1). Hexagon 2611.00661v1, 19 November 2026. [PDF](https://hexagonmath.org/pdf/2611.00661v1) · [LaTeX](paper/main.tex)

## Check the four-state example

The full suite was tested with Python 3.14. In a virtual environment, run these commands from the repository root. Leave assertions enabled.

~~~sh
python -m pip install -r requirements.txt
python -B run_checks.py
~~~

To inspect the exact values, run the comparator calculation separately.

~~~sh
python -B checks/check_ordered_completion.py
~~~

[The main calculation](checks/check_ordered_completion.py) starts from the integer entries of the generator in the paper. It checks stationarity, nonnormality, the two-sided eigenvector and the quadratic identity on its fast subspace. The code constructs the reversible comparator from successive partial sums of the eigenvector, giving path rates $10/9$, $11/3$ and $9/7$. It verifies both characteristic polynomials, $2\lt\gamma\lt\beta$ and the rational Rayleigh bound $42611/17745$.

The companion includes two further tests.

- [Four-parameter family](checks/check_affine_family.py) checks the matrix identities, exact uniform entry and frequency bounds and all 16 corners of the parameter box.
- [Interacting paths](checks/check_interacting_family.py) constructs 16-state and 64-state chains using two independent formulas. It compares their rates, coordinate restrictions and shared tensor modes.

These checks concern finite algebra. The uniform error control, lower bound for stopped histories and extension to arbitrary chain lengths rely on arguments in the paper.

## Source and reuse

The [paper sources](paper/) reproduce the [Hexagon deposit](https://hexagonmath.org/src/2611.00661v1) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) with the contact email omitted. To build the article, run `latexmk -pdf main.tex` in `paper/` with a TeX Live installation. The manuscript retains its AI-use disclosure.

The Python files are separate research supplements. This repository makes no additional license grant for them.

## What is being claimed

For some connected simple bipartite graph R, every vertex of degree three,
with girth exactly six, and some finite simple host G, the density of
homomorphisms from R to G is strictly below the edge density of G raised
to the number of edges of R. R is obtained by completing many copies
of a 16-vertex graph. The 16-vertex graph is not itself regular.
The proof is existential. It does not certify a numerical graph pair.

The finite computer-assisted step is the table in §3. The Fourier
reduction, insertion bounds, four exceptional counts, parity argument,
type weighting, norm bound and completion are mathematical arguments
in the paper. There is no full Lean formalization.

## Minimal check

From a new extraction, run these commands with Python 3.11 or later
and assertions enabled. No network, external data or solver is needed.

~~~sh
shasum -a 256 -c MANIFEST.sha256
python3 -B verify/cubic-parity/count.py
python3 -B verify/cubic26-revised-opus/census.py
~~~

The main check reconstructs the seed from the dual triangles, checks
the face and coloring facts, and loops over 877 set partitions.
The second reimplementation starts from an equator and two poles.
Its two-component table uses True for the restricted cut case and False
for the unsigned case. A third implementation is available with
`python3 -B verify/cubic26-parity-opus/struct_and_rank.py`.

The 548 connected partitions with two through six parts produce 63
principal and 106,720 nonprincipal rank profiles. Four nonprincipal
profiles attain equality in the elementary recurrence. The checker
verifies that all four have precisely the octahedral structure and
weight handled by the separate hand proof. The ranks of differences
on opposite pairs are three. Edges have rank two. All four are covered
by the same bound of 18 in the paper.

## Expanded checks

~~~sh
python3 -B verify/cubic-parity/check.py
python3 -B verify/cubic26-full-neon/check_independent.py
python3 -B verify/cubic26-full-neon/check_adversarial_deep.py
python3 -B verify/cubic26-revised-opus/analytic.py
python3 -B verify/cubic-parity/verify_transfer.py
python3 -B verify/cubic-parity/switches.py
~~~

The first command needs a C++17 compiler called c++. It includes the
rank census and the endomorphism check. FACTOR-1 refers to the
deliberately broken variant. FACTOR-2 is the formula in the paper.
Five negative controls test a changed subdivision, an empty census,
an inflated insertion cost, omitted six-part cases and the missing
factor of two. One supplementary program uses labels referring to the
initial draft. The coefficient-two rule is the one to check.

The remaining commands are auxiliary stress tests, including independent
finite checks, concrete small fields, matching identities and simulated
completions. Some are floating-point experiments. They do not establish
uniform asymptotic estimates. In particular, the simulation does not
construct the final counterexample.

The final test fixes a proper edge coloring and takes m = n = 1 in §7.
It examines all 20,736 choices of the twelve bijections in that case.
The specified rule found a far edge at every necessary step. It removed
all squares and retained the seeds. To exercise the join independently,
it joined two disjoint copies of every resulting graph. Removing the
separation condition allowed both collisions and new squares. These
checks cover graph structure only. They make no claim that any graph
from the finite test has a homomorphism deficit.

## Lean verification of §3

[Definitions](lean/mm/Mm/CubicCensus/Challenge.lean) ·
[Universal bound](lean/mm/Mm/CubicCensus/Bound.lean) ·
[Expanded statement](lean/mm/Mm/CubicCensus/Main.lean) ·
[Sharpness](lean/mm/Mm/CubicCensus/Exceptions.lean) ·
[Classification](lean/mm/Mm/CubicCensus/Result.lean)

CubicCensus.classification proves that a valid profile is nonprincipal and
admits no insertion order with strict saving if and only if it is one of
the four exceptional octahedral forms. The four contractions 04, 23, 24
and 35 all occur as abstract profiles. The minimum elementary insertion
cost is 19 for each. The geometric saving to 18 needs the argument in §3.

Lean also verifies the 877 set partitions, the six partition-list counts and
the structural facts in GeometrySection1. The proposition CensusTableCounts
is defined for reference. Its full histogram of principal and nonprincipal
profiles is checked separately in Python. No theorem assumes that histogram.

From the proof directory with the toolchain and cache described below, run

~~~sh
python3 -Bu verify/cubic-census-lean/regenerate.py
python3 -Bu verify/cubic-census-lean/replay.py
~~~

The first command reconstructs and compares the five generated modules.
The second works in a fresh directory. It compiles the 14 modules serially
from source, checks axioms, exercises negative controls and replays all
modules in both kernel checker modes. Python produces the certificates.
The Lean kernel verifies their coverage and the soundness of each case.
Gemini 4 Neon developed the initial formalization and certificate construction.
GPT-6.3 Astra completed the proof and the exception analysis and wrote the
replay tests.

## Lean verification of §6

[Challenge](lean/mm/Mm/CubicParity/Challenge.lean) ·
[Local proof](lean/mm/Mm/CubicParity/Main.lean)

The checked implication of §6 starts with a finite Markov operator and
an assumed centered product estimate. In the notation of the paper,
the latter follows by applying the 3/2 to 3 bound to uv and then
Hölder to the product, and raising to the sixth power. The formal
conclusion is strict contraction on nonconstant nonnegative inputs
written as squares. No upper bound for the finite-field operator and
no graph homomorphism theorem is inferred by Lean alone.

Both Lean replays require the pinned Lean 4.37.0 toolchain and
precompiled Mathlib dependencies in lean/mm/.lake/packages at the
manifest revisions. From an existing cache they can be linked.
For §6 the command from the proof directory is

~~~sh
python3 -Bu verify/cubic26-hc-lean/replay.py
~~~

The allowed axioms are propext, Classical.choice and Quot.sound.
The checker modes are part of Lean. The deliberately altered
statements and other negative controls are outside the proof modules.

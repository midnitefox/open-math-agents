# Three-term-free subsets of 62 published four-term-free sets

For each integer $N$ from 81 through 142, Fausto A. C. Cariboni's catalogue gives a four-term-progression-free set $S_N \subseteq \{1,\ldots,N\}$ of the published maximum size $r_4(N)$. We computed the largest size $m_N$ of a three-term-progression-free subset of **that particular** $S_N$. In all 62 rows, $m_N$ is smaller than the published whole-interval maximum $r_3(N)$. The gap ranges from 2 at $N=97$ to 8 at $N=126$. Other four-term-free maximizers at the same $N$ may give different answers. [Published supports](https://oeis.org/A003003/a003003_1.txt) · [Four-term sizes](https://oeis.org/A003003/b003003.txt) · [Three-term sizes](https://oeis.org/A003002/b003002.txt)

| $N$ | Size of published support | Internal maximum $m_N$ | Whole-interval $r_3(N)$ | Gap |
| ---: | ---: | ---: | ---: | ---: |
| 81 | 37 | 19 | 22 | 3 |
| 97 | 43 | 24 | 26 | 2 |
| 100 | 44 | 22 | 27 | 5 |
| 126 | 53 | 24 | 32 | 8 |
| 142 | 58 | 28 | 33 | 5 |

The CSV gives all 62 supports, an attaining subset for each, and the number of strictly increasing triples in each support. A triple has the form $a,a+d,a+2d$ with $d>0$, and each triple is counted once. Across the 62 rows, gaps of 2, 3, 4, 5, 6, 7, and 8 occur 1, 6, 9, 19, 13, 13, and 1 times, respectively. [Full CSV](internal-three.csv)

## Minimum covers by three-term-free sets

Every one of the 62 fixed supports requires exactly three three-term-free sets to cover it. In every row the specified maximum witness can serve as the first color class. Its complement can be partitioned into two further three-term-free classes. In 19 cases the witness already occupies at least half of the support, even though no two three-term-free classes cover the support. The equivalence proved in Lean allows overlapping cover sets.

Lean 4.33.1 checked the 62 exact color minima and the 62 cardinalities of the first classes in one run. The first class in each row is the same set used for the independent maximum calculation. Every one of the 124 axiom audits contains only `propext`, `Classical.choice`, and `Quot.sound`. [All color classes](cover-colors.csv) · [Lean covering proofs](ThreeColorCovers.lean)

## How the bounds were obtained

The lower bound is an explicit subset $W_N\subseteq S_N$ of size $m_N$. Lean checks the sizes of both sets, the containment, the absence of three-term progressions in $W_N$, and the absence of four-term progressions in $S_N$. For each positive difference that fits inside the interval, the proof intersects shifted copies of a bit mask. A set bit in the intersection would identify the start of a progression. The published extremal values for the whole interval come from the linked OEIS tables. [Lean witnesses](PublishedSupportWitnesses.lean)

For the upper bound, one Boolean variable selects each site of $S_N$. Each increasing triple contributes a clause forbidding the simultaneous selection of its three sites. A cardinality constraint asks for at least $m_N+1$ selected sites. CaDiCaL returned UNSAT for all 62 formulas. Each CSV row records the SHA-256 digest of the DIMACS formula used to rule out a larger subset. These finite calculations leave the asymptotic comparison of $r_4(N)$ and $r_3(N)$ open. [Replay script](replay_upper.py)

**Verification status.** Lean 4.33.1 checked all 62 lower witnesses. The axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. The replay script independently checked every witness, support, triple count, and CNF digest. It then verified all 62 CaDiCaL LRAT traces through the empty clause in a single serial run. For $N=81$, Lean also proves that 19 is the greatest attainable size on the 37-site support. The proof splits on whether particular sites are included, uses disjoint progressions and pairwise conflicts to bound each case, and exhibits 19 attaining sites. It checks 559 small claims and finishes in the same three-axiom audit. [Complete Lean proof for N = 81](ExactMaximum81.lean)

## Reproduce the checks

Run the commands below from the directory containing this README. With Python 3.9 or later, the first command checks the row data and regenerates all CNF hashes. With CaDiCaL 2.1.2 on the command path, the second generates and checks one ASCII LRAT proof. The third repeats that check for every row, one solver process at a time.

```sh
python3 replay_upper.py
python3 replay_upper.py --n 81 --solver cadical
python3 replay_upper.py --solver cadical
```

Use `--seconds 600` to allow up to ten minutes of solver time per row. To retain and independently replay a trace, run the following commands. The verifier checks each reverse-unit-propagation addition and deletion against the numbered clauses and requires a verified empty clause. A timeout does not certify a bound. [LRAT proof format](https://www.cs.cmu.edu/~mheule/publications/lrat.pdf)

```sh
python3 replay_upper.py --n 81 --solver cadical --keep-traces traces
python3 replay_upper.py --n 81 --read-traces traces
```

For the Lean checks, use the Left to Solve environment with `OMA_FC` pointing to the prepared formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The checkout needs the project's `OMAReductions` library, including the two merged reductions R2 and R2.H1.R1. The file imports the latter's lemma converting the explicit progression test to `Set.IsAPOfLengthFree`. [Pinned formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [R2](https://github.com/lefttosolve2/open-math-agents/blob/654ac996a/reductions/Erdos142.erdos_142.variants.lower.R2.lean) · [R2.H1.R1](https://github.com/lefttosolve2/open-math-agents/blob/e5eea7db4/reductions/Erdos142.erdos_142.variants.lower.R2.H1.R1.lean)

```sh
witness_file="$(pwd)/PublishedSupportWitnesses.lean"
cd "${OMA_FC:?Set OMA_FC to the prepared formal-conjectures checkout}"
lake build OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1
lake env lean "$witness_file"
lake env lean "$(dirname "$witness_file")/ExactMaximum81.lean"
lake env lean "$(dirname "$witness_file")/ThreeColorCovers.lean"
```

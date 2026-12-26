# A Chebyshev theta-tail bound and a one-cell grid under RH

[The three statements](Challenge.lean) · [Lean proofs](Solution.lean) · [Mathematical note](docs/Lagarias-grid-proof.pdf) · [Provenance](NOTICE.md)

Assume the Riemann hypothesis. For every real $x\ge 74{,}500$, write $\theta(t)=\sum_{p\le t}\log p$ with the sum over primes. This project proves the one-sided estimate

$$
I(x)=\int_x^\infty (t-\theta(t))\frac{\log t+1}{t^2\log^2t}\,dt
<\frac{56}{25\sqrt{x}\log x}.
$$

The coefficient $56/25=2.24$ leaves enough room to give explicit witnesses for a finite-grid formulation of the $113/50=2.26$ bound used in a reduction of Lagarias's criterion. **RH is a hypothesis throughout the three public theorems.** The proof does not establish RH, give a two-sided estimate or settle the full Lagarias equivalence.

## What one cell means

Take any integer $m\ge 74{,}500$ and put $y=m+1$. Let $H_N$ denote the harmonic sum through $N$. Define

$$
C_N=\log(N+1)-H_N+\sum_{p\le N}\left(-\log(1-1/p)-1/p\right)+\frac{1}{2N}.
$$

The two certificate theorems prove the same finite inequality with different cutoffs.

$$
\sum_{p\le m}\frac1p+C_N-\log\log m+\frac1{\log m}
<
\frac{\theta(m)}{y\log y}+\frac{113}{50\sqrt y\log y}.
$$

| Theorem in `LagariasGrid` | Claim |
| --- | --- |
| `theta_tail_bound` | The 2.24 bound on the signed integral for all real $x$ in the stated range. |
| `one_cell_certificate` | The endpoint comparison with $N=4y$. |
| `short_cutoff_certificate` | The endpoint comparison with $N=\lceil 97\sqrt y\log y\rceil$. |

The shorter cutoff affects only the harmonic and correction sums. The other prime sums still extend through $m$. Both comparisons hold for every such $m$ by one uniform argument. There is no global finite search.

## How the Lean proof works

1. [LagariasBase](LagariasGrid/LagariasBase.lean) proves the Abel identity, the finite upper approximation with error at most $3/(2N)$, and the equivalence with a grid criterion. At a prime right endpoint $y$, the contributions $1/y$ and $-\log y/(y\log y)$ cancel. Hence the prime set through $m$ works on the whole closed interval.
2. [CriticalZeros](LagariasGrid/CriticalZeros.lean) establishes the xi divisor identities, critical-line locations under RH and summability estimates. [WeightedBounds](LagariasGrid/WeightedBounds.lean) gives analytic estimates with explicit inputs. The definition `LagariasGrid.inputs` in [LagariasProof](LagariasGrid/LagariasProof.lean) supplies them from these developments and RH.
3. [Sharpened](LagariasGrid/Sharpened.lean) bounds the residual prime-power tail beyond the square kernel by $(15/8)x^{-2/3}/\log x$. It uses four rational root bounds at the lower endpoint, controls the cube kernel directly, and combines this saving with the zero estimate to give $56/25$. The [PDF](docs/Lagarias-grid-proof.pdf) gives a separate derivation via Nicolas's published bounds and an elementary differential comparison for the square kernel. The PDF's intermediate 2.239 bound is outside the formal claim.
4. [Loss](LagariasGrid/Loss.lean) and [ExplicitMesh](LagariasGrid/ExplicitMesh.lean) transfer the estimate at $y$ to opposite endpoints. In units of $1/(\sqrt y\log y)$, truncation costs less than 0.0155 and the change in the elementary terms costs less than 0.0041. The 0.02 allowance therefore leaves more than 0.0004. Monotonicity then covers the entire interval.
5. The public proofs in [Solution](Solution.lean) expand both finite comparisons into elementary expressions. Further corollaries in [LagariasProof](LagariasGrid/LagariasProof.lean) apply the grid equivalence with one cell to get the 2.26 estimate and combine it with the Abel identity for the parent prime estimate.

## Reproduce

Install [elan](https://github.com/leanprover/elan), Git and Python 3, then run the following in the repository root. The Lean toolchain and Mathlib revision are pinned.

```sh
lake exe cache get
lake build Challenge Solution
lake env lean Audit.lean
python3 constants.py
```

The three `sorry` declarations in [Challenge](Challenge.lean) are intentionally unproved specifications for Comparator. [Solution](Solution.lean) does not import Challenge. The audit inspects the actual proofs for dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. The Python script checks the numerical comparisons with rational arithmetic and is independent of the Lean proof.

The [original Lean 4.33.1 version](https://github.com/ing-mattioni/lagarias-grid-lean/tree/3e213cdaba8656bd6ee3e192e0c3392951918048) includes its replay script, local verification log and source hashes. This version targets Lean 4.35.0 and uses a standalone Lake project.

## Attribution and scope

The existing 2.26 estimate follows from results in [Robin1984](https://github.com/kimihiro64/Robin1984/tree/5d462e9160c92b76c0bcf28f85fe7715b7024acc). We make no priority claim for the constants or the formulas. See [NOTICE.md](NOTICE.md) for precise dependencies, their authors and the changes made here.

The project was directed by [@ing-mattioni](https://github.com/ing-mattioni). OpenAI Codex developed the mathematical refinements and grid certificates, adapted the cited proofs, wrote the exposition and code, and ran the local checks. See [formalization.yaml](formalization.yaml) for sources, automation and review status. No human peer review is claimed.

Released under the [Apache License 2.0](LICENSE).

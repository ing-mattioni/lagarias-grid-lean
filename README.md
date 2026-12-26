# A single comparison per unit interval in the Lagarias criterion

**Scope.** The Riemann hypothesis is an explicit hypothesis. For the first-weight theta integral with sign t − θ(t), the normalized value √x log(x) I(x) is strictly less than 56/25 for every real x ≥ 74500. This gives slack of 1/50 against the assigned 113/50 threshold. The public 113/50 estimate and all prior work are credited in NOTICE.md.

[Read the mathematical proof (PDF)](docs/Lagarias-grid-proof.pdf) · [Sources and credit](NOTICE.md) · [Local axiom checks](verification.txt)

This version was checked with Lean 4.33.1. The repository is maintained by [@ing-mattioni](https://github.com/ing-mattioni). OpenAI Codex developed the estimates and grid argument, adapted the cited proofs, and generated the exposition and code under the maintainer’s direction. No human peer review is claimed.

## What to inspect

Open LagariasProof.lean for the five results checked at the end of the file. The theorem names are in the namespace `LagariasGrid`.

| Theorem | Statement under RH |
| --- | --- |
| `strengthened` | Normalized integral below 2.24 on the full real ray. |
| `shorter_grid` | The single mixed-endpoint comparison holds with correction cutoff ⌈97√y log y⌉, y = m + 1. |
| `explicit_grid` | The same comparison holds with N = 4(m + 1). |
| `h2` | The exact H2 from the project, using `via_grid explicit_grid`. |
| `prime_benchmark` | The parent H3 estimate for every allowed finite set of primes, by H1 and H2. |

The grid argument needs the stronger bound only at integer right endpoints. With one cell per closed unit interval, the two errors in units of 1/(√y log y) cost less than 0.0155 and 0.0041. The endpoint comparison thus retains more than 0.0004 of slack. The cutoff controls the harmonic and Euler correction terms. It does not shorten the prime sums through m. The theorem covers infinitely many intervals by a uniform proof of the same comparison, without enumeration.

## Proof structure

1. The H1 file fetched as LagariasBase.lean proves the finite approximation, cancellation at prime endpoints and the equivalence `conditional_grid_iff`. It also supplies the real-variable Mertens and integrability inputs.
2. CriticalZeros.lean proves the xi divisor identities and the needed zero moments under RH. WeightedBounds.lean packages the analytic estimates conditional on specified inputs. The definition `inputs` constructs that package in full.
3. Sharpened.lean uses rational root bounds at 74500 to replace the coefficient 2 for the residual prime powers by 15/8, then proves a normalized bound of 56/25. The PDF instead uses Nicolas's published bounds and an elementary differential comparison for the square contribution. The PDF's intermediate 2.239 estimate belongs to that written argument. Both routes give 2.24.
4. Loss.lean bounds the change of the elementary function on a unit interval. ExplicitMesh.lean proves the one-cell comparison, the ceiling cutoff estimate and the implication back to H2. LagariasProof.lean assembles the estimates and combines H2 with H1 using the project's own reduction.

## Checking the constants

Run `python3 constants.py` for the rational comparisons in both derivations, including bounds for the logarithms and the Euler constant. The script uses Python's standard library. The analytic input theorems are checked separately in Lean.

## Reproduction

Use a machine with Python 3.12 or later, Git, elan with Lake, network access to GitHub and the Mathlib cache, and space for the Lean toolchain and Mathlib build. Run the following in the extracted directory.

```sh
python3 replay.py
```

The script verifies the downloaded inputs against the recorded SHA-256 digests, prepares a dedicated Formal Conjectures working tree under build/, retrieves the cache and compiles the modules sequentially. The project selects Lean 4.33.1. Use `--prepare-only` for source staging without compilation. Use a fresh `--work DIRECTORY` for a separate rebuild. No credentials, project lease or submission are required.

The final module prints the axioms of all five theorems. The script checks each list against propext, Classical.choice and Quot.sound. See verification.txt for the local results and procedure. Some upstream files produce style and deprecation warnings. The package is a standalone reproduction of these results, outside the single-file submission format.

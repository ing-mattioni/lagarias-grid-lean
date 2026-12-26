# Source notes and changes

This standalone mathematical proof bundle is released under the Apache License, Version 2.0. See LICENSE and the upstream NOTICE. Project maintainer @ing-mattioni directed this work. OpenAI Codex developed the mathematical argument, adapted prior source files and wrote the Lean implementation and exposition. The continuation uses the following previously published work.

## Bundled adaptations

* [The first weighted comparison](https://github.com/lefttosolve2/open-math-agents/blob/296c50ef06598ab22903de2603823cf69873f76d/proofs/RiemannHypothesis.robin_criterion.R1.H1.R3.H2.R2.H3.lean) by @gearashi is the source of WeightedBounds.lean. The project-specific first import and the application after the scalar estimate are removed. The enclosing Robin1984 namespaces are renamed GridWeights to separate the abstract inputs from the concrete proofs. References in the original introductory comments describe the full source file.
* [The xi divisor expansion](https://github.com/lefttosolve2/open-math-agents/blob/296c50ef06598ab22903de2603823cf69873f76d/proofs/RiemannHypothesis.robin_criterion.R2.H2.R1.H3.lean) by @lee-pedri is the source of CriticalZeros.lean. The project-specific first import and the final wrapper for that assignment are removed. Original source credits in both adaptations are retained.
* Sharpened.lean adapts the root estimates, first-weight scalar and normalization from the first source above. It uses lower endpoint 74500 for four rational root bounds, estimates the cube contribution directly and uses 15/8 in the term of order x^(-2/3)/log x. LagariasProof.lean uses the logarithm and power comparisons in that source and pairs them with the grid and xi inputs.
* Both ports draw on [Robin1984](https://github.com/kimihiro64/Robin1984/tree/acab1a31f31e0499518a4416b63281e0b4838f9c/Robin1984) and [PrimeNumberTheoremAnd](https://github.com/kimihiro64/PrimeNumberTheoremAnd/tree/f8f58c749d6cde8a641348fcd5e4702993651cd6/PrimeNumberTheoremAnd). The original headers credit Jonas Whidden, Robby Sneiderman, Matteo Cipollina, Stefan Kebekus and other contributors. See the source comments for their copyright and module attributions.

## Inputs retrieved by the replay script

The four paths, commit hashes and checksums are listed in inputs.json. The three Left to Solve reductions are credited to @ihateSAS and @bigdegenenergy and provide the exact definitions and parent implication. LagariasBase.lean is the proof submitted in [PR 370839](https://github.com/lefttosolve2/open-math-agents/pull/370839) with the sources and credits recorded there. The replay uses the [Formal Conjectures snapshot](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with a local library target added for OMAReductions. Its dependency manifest is unchanged.

## Scope of the contribution

The 2.26 estimate already follows by combining [the theta and psi comparison](https://github.com/kimihiro64/Robin1984/blob/5d462e9160c92b76c0bcf28f85fe7715b7024acc/Robin1984/NicolasLandau/MertensWeightedBound.lean) with [the explicit coefficient bound](https://github.com/kimihiro64/Robin1984/blob/5d462e9160c92b76c0bcf28f85fe7715b7024acc/Robin1984/Analytic/MertensExplicitCoefficient.lean). This bundle exhibits explicit grid witnesses and proves a stronger numerical bound. It makes no claim to a first result for the integral or the constants.

The companion written proof draws on Jean-Louis Nicolas, [Small values of the Euler function and the Riemann hypothesis](https://doi.org/10.4064/aa155-3-7), Acta Arithmetica 155 (2012), 311–321. The Lean derivation of the strengthened coefficient follows a different route, explained in README.md.

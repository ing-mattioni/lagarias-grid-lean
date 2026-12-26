module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The two Lagarias reduction interfaces used by this proof

Adapted from the Left to Solve reductions by @bigdegenenergy under Apache-2.0.
Only the parent H3 definition and its H1/H2 reduction are needed.
See NOTICE.md for the two original files at their pinned commit.
-/

@[expose] public section

open Real Finset MeasureTheory
namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3

def H3 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 74500 ≤ H →
    ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) →
      (∑ p ∈ T, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
        (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - log p / (H * log H))) +
        H / (H * log H) <
        eulerMascheroniConstant + log (log H) +
          (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (log H)⁻¹)

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3_H3_R1

open Real Finset MeasureTheory

/-- Unconditional Mertens constant and Abel-summation remainder identity for `∑_{p ≤ H} 1 / p`. -/
def H1 : Prop :=
  ∃ M : ℝ,
    (∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) →
      ∑ p ∈ T, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) ≤ eulerMascheroniConstant - M) ∧
    (∀ H : ℝ, 2 ≤ H →
      (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ))) - log (log H) - M +
        (H - Chebyshev.theta H) / (H * log H) =
      ∫ t in Set.Ioi H, (t - Chebyshev.theta t) * ((log t + 1) / (t ^ 2 * (log t) ^ 2)))

/-- Conditional RH upper bound for the first-weight Chebyshev theta tail integral for `74500 ≤ H`. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 74500 ≤ H →
    (∫ t in Set.Ioi H, (t - Chebyshev.theta t) * ((log t + 1) / (t ^ 2 * (log t) ^ 2))) <
      (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (log H)⁻¹)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3.H3 := by
  rintro ⟨M, hEuler, hMertens⟩ hTail hRH H hH T hT
  have h1 := hEuler T hT
  have h2 := hMertens H (by linarith)
  have h3 := hTail hRH H hH
  have hSplit :
      (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - log (p : ℝ) / (H * log H))) + H / (H * log H) =
        (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ))) + (H - Chebyshev.theta H) / (H * log H) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Chebyshev.theta_eq_sum_primesLE, sub_div]
    ring
  linarith [h1, h2, h3, hSplit]

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3_H3_R1

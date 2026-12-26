module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import LagariasGrid.LagariasProof

/-!
# A conditional theta-tail bound and two finite certificates

All three claims assume the Riemann hypothesis. The first is a one-sided bound
on the signed integral with the sign convention of the Lagarias reduction.
The other two give finite comparisons at opposite endpoints of every closed
unit interval above the threshold. Only the harmonic sum and the logarithmic
Euler correction depend on the choice of cutoff.

The analytic proof separates the contributions of prime powers and zeta zeros.
A coefficient of 15/8 in the residual prime-power bound gives room to absorb
both errors in the finite comparisons. The grid proof uses the integral
estimate at integer right endpoints, the finite Abel approximation, and
monotonicity of the elementary factors. The extra prime at a prime right
endpoint cancels from the Abel identity.
-/

public section

open MeasureTheory Real

namespace LagariasGrid

private theorem correction_on_primes (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, OMA.LagariasRemainder.term p) =
      ∑ p ∈ Nat.primesLE N, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := by
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [OMA.LagariasRemainder.term, Mertens.M_eq_summand, if_pos (Nat.prime_of_mem_primesLE hp)]

/-- Under RH the integral of the weighted difference between the identity
function and Chebyshev's theta function, from any real x at least 74500 to
infinity, is strictly less than 2.24 divided by √x log x. -/
theorem theta_tail_bound (hr : RiemannHypothesis) (x : ℝ) (hx : 74500 ≤ x) :
    (∫ t in Set.Ioi x, (t - Chebyshev.theta t) * ((log t + 1) / (t ^ 2 * (log t) ^ 2))) <
      (56 / 25 : ℝ) * (x ^ (-(1 / 2 : ℝ)) * (log x)⁻¹) := by
  exact strengthened hr hx

/-- Under RH one comparison suffices on each unit interval with integer
left endpoint m at least 74500. Choose the correction cutoff N = 4(m + 1).
Evaluate the elementary terms on the left at m and the terms on the right
at y = m + 1. The endpoint comparison uses the coefficient 113/50 = 2.26. -/
theorem one_cell_certificate (hr : RiemannHypothesis) (m : ℕ) (hm : 74500 ≤ m) :
    let y : ℝ := (m : ℝ) + 1
    let N : ℕ := 4 * (m + 1)
    (∑ p ∈ Nat.primesLE m, 1 / (p : ℝ)) - ((harmonic N : ℝ) - log ((N : ℝ) + 1)) +
      (∑ p ∈ Nat.primesLE N, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
      1 / (2 * (N : ℝ)) - log (log m) + 1 / log m <
      Chebyshev.theta m / (y * log y) +
        (113 / 50 : ℝ) * (y ^ (-(1 / 2 : ℝ)) * (log y)⁻¹) := by
  have h := explicit_grid hr m hm
  unfold OMA.LagariasRemainder.gridLeft at h
  rw [correction_on_primes] at h
  exact h

/-- Under RH the same endpoint comparison holds when the correction cutoff
is the ceiling of 97 √y log y. The reciprocal-prime sum and Chebyshev's
theta function still include all primes through m. -/
theorem short_cutoff_certificate (hr : RiemannHypothesis) (m : ℕ) (hm : 74500 ≤ m) :
    let y : ℝ := (m : ℝ) + 1
    let N : ℕ := ⌈97 / (y ^ (-(1 / 2 : ℝ)) * (log y)⁻¹)⌉₊
    (∑ p ∈ Nat.primesLE m, 1 / (p : ℝ)) - ((harmonic N : ℝ) - log ((N : ℝ) + 1)) +
      (∑ p ∈ Nat.primesLE N, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
      1 / (2 * (N : ℝ)) - log (log m) + 1 / log m <
      Chebyshev.theta m / (y * log y) +
        (113 / 50 : ℝ) * (y ^ (-(1 / 2 : ℝ)) * (log y)⁻¹) := by
  have h := shorter_grid hr m hm
  unfold OMA.LagariasRemainder.gridLeft at h
  rw [correction_on_primes] at h
  exact h

end LagariasGrid

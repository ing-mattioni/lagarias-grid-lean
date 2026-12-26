import ExplicitMesh
import Sharpened
import CriticalZeros

/-!
# Explicit witnesses for the Lagarias theta-tail grid under RH

The proof of the assigned H2 statement below passes through the one-cell
grid certificate. The strengthened estimate is also recorded on its own.
-/

open MeasureTheory Set Real OMA.LagariasRemainder

namespace LagariasGrid

/-- Assemble the two analytic inputs from the Abel and xi developments. -/
@[instance_reducible] noncomputable def inputs (hr : RiemannHypothesis) : GridWeights.Premises where
  M := Mertens.M
  lower := LagariasComparison.euler_correction_le
  recip := by
    intro x hx
    have h := (LagariasComparison.theta_tail_integrable_of_log_saving
      (by simpa only [Real.rpow_one] using PNT983.result 1)).mono_set (Ioi_subset_Ioi hx)
    exact ⟨h, LagariasPartial.reciprocal_eq hx LagariasComparison.prime_reciprocal_limit h⟩
  I := RiemannXiDivisorZeroIndex
  z := riemannXiDivisorZeroValue
  c := logDeriv Complex.riemannXi 0
  ne := riemannXiDivisorZeroValue_ne_zero
  re := Robin1984.riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis hr
  s32 := summable_riemannXiDivisorZero_norm_inv_rpow (by norm_num)
  s2 := summable_riemannXiDivisorZero_norm_inv_sq
  sum := Robin1984.robinXiZeroConstant_eq_of_riemannHypothesis hr
  hc := neg_two_mul_logDeriv_riemannXi_zero_eq
  ex := fun _ hs => Robin1984.neg_riemannZeta_logDeriv_eq_xiDivisor_tsum hs

/-- The project uses t − theta(t) where Nicolas uses the opposite sign. -/
theorem signed_identity {x : ℝ} (hx : 2 ≤ x) :
    abelTail x = -GridWeights.nicolasK x := by
  unfold abelTail GridWeights.nicolasK
  rw [← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  have ht' : 1 < t := lt_trans (by linarith : 1 < x) ht
  have hp : 0 < t := by linarith
  have hl := log_pos ht'
  change (t - Chebyshev.theta t) * ((log t + 1) / (t ^ 2 * log t ^ 2)) =
    -((Chebyshev.theta t - t) * ((1 / log t + 1 / log t ^ 2) / t ^ 2))
  rw [← neg_mul, neg_sub]
  congr 1
  field_simp

theorem strengthened (hr : RiemannHypothesis) {x : ℝ} (hx : 74500 ≤ x) :
    abelTail x < (56 / 25 : ℝ) * scale x := by
  let _ : GridWeights.Premises := inputs hr
  rw [signed_identity (by linarith : 2 ≤ x)]
  exact GridWeights.improved_nicolas hx

/-- At N = 4x, the normalized error is less than 0.0155. -/
theorem truncation [GridWeights.Premises] {x : ℝ} (hx : 74500 ≤ x) :
    3 / (2 * (4 * x)) < (155 / 10000 : ℝ) * scale x := by
  have hp : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have h := GridWeights.robin_log_mul_rpow_neg_le
    (b := (74500 : ℝ)) (by norm_num) hx (r := (1 / 2 : ℝ)) (by norm_num)
    (by linarith [GridWeights.robin_log_74500_bounds.1])
  have hb := mul_le_mul GridWeights.robin_log_74500_bounds.2
    (GridWeights.robin_large_height_log_and_powers
      (H := (74500 : ℝ)) le_rfl).2.2 (by positivity) (by norm_num)
  have ht : (3 / 8 : ℝ) * (log x * x ^ (-(1 / 2 : ℝ))) < 155 / 10000 := by
    linarith only [h, hb]
  have hpow : x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) = x⁻¹ := by
    rw [← rpow_add hp]
    norm_num
    exact Real.rpow_neg_one x
  calc
    _ = (3 / 8 : ℝ) * (log x * x ^ (-(1 / 2 : ℝ))) * scale x := by
      unfold scale
      have hcancel : (log x * x ^ (-(1 / 2 : ℝ))) *
          (x ^ (-(1 / 2 : ℝ)) * (log x)⁻¹) = x⁻¹ := by
        calc
          _ = (log x * (log x)⁻¹) * (x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ))) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hl.ne', one_mul, hpow]
      rw [mul_assoc, hcancel]
      ring
    _ < _ := mul_lt_mul_of_pos_right ht (scale_pos hx)

/-- A sublinear cutoff for the harmonic and Euler corrections. -/
theorem shorter_grid (hr : RiemannHypothesis) (m : ℕ) (hm : 74500 ≤ m) :
    gridLeft m (cutoff (m + 1)) m < gridRight m (m + 1) := by
  let _ : GridWeights.Premises := inputs hr
  have hm' : (74500 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : (74500 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hlog : 11 ≤ log m := by
    linarith [(GridWeights.robin_large_height_log_and_powers hm').1]
  exact one_cell hm hlog (cutoff_spec hx).1 (cutoff_spec hx).2 (strengthened hr hx)

/-- No search over cutoffs or subdivisions is needed. -/
theorem explicit_grid (hr : RiemannHypothesis) (m : ℕ) (hm : 74500 ≤ m) :
    gridLeft m (4 * (m + 1)) m < gridRight m (m + 1) := by
  have hm' : (74500 : ℝ) ≤ m := by exact_mod_cast hm
  let _ : GridWeights.Premises := inputs hr
  have hx : (74500 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hlog : 11 ≤ log m := by
    linarith [(GridWeights.robin_large_height_log_and_powers hm').1]
  refine one_cell hm hlog (by omega) ?_ (strengthened hr hx)
  push_cast
  exact truncation hx

/-- The exact H2 from the parent reduction, proved by the discrete grid. -/
theorem h2 : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3_H3_R1.H2 :=
  via_grid explicit_grid

/-- Combine H1 and H2 to discharge the parent prime benchmark. -/
theorem prime_benchmark : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3.H3 :=
  OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3_H3_R1.main OMA.solution h2

end LagariasGrid

#print axioms LagariasGrid.strengthened
#print axioms LagariasGrid.shorter_grid
#print axioms LagariasGrid.explicit_grid
#print axioms LagariasGrid.h2
#print axioms LagariasGrid.prime_benchmark

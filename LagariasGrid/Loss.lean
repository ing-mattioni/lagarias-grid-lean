module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

open Real

namespace LagariasGrid

/-- The loss from evaluating the decreasing elementary terms at the left
endpoint is below 0.0041 in the normalization of the right endpoint. -/
theorem loss {m : ℝ} (hm : 74500 ≤ m) (hlog : 11 ≤ log m) :
    (-log (log m) + 1 / log m) - (-log (log (m+1)) + 1 / log (m+1)) <
      (41 / 10000 : ℝ) * ((m+1)^(-(1 / 2 : ℝ)) * (log (m+1))⁻¹) := by
  have hp : 0 < m := by linarith
  have hq : 0 < m + 1 := by linarith
  have hl : 0 < log m := by linarith
  have hr : 0 < log (m+1) := log_pos (by linarith)
  have hs : 0 < √(m+1) := sqrt_pos.mpr hq
  have hd : log (m+1) - log m ≤ 1 / m := by
    rw [← log_div hq.ne' hp.ne']
    refine (log_le_sub_one_of_pos (div_pos hq hp)).trans ?_
    field_simp
    linarith
  have hg : log (log (m+1)) - log (log m) ≤ log (m+1) / log m - 1 := by
    rw [← log_div hr.ne' hl.ne']
    exact log_le_sub_one_of_pos (div_pos hr hl)
  have hu : log (m+1) + 1 ≤ 11 / 10 * log m := by
    have h : 1 / m ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have ht : √(m+1) ≤ m / 270 := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hm hp.le]
  rw [rpow_neg hq.le, ← sqrt_eq_rpow]
  calc
    _ ≤ (log (m+1) / log m - 1) + 1 / log m - 1 / log (m+1) := by linarith only [hg]
    _ = (log (m+1) - log m) * (log (m+1) + 1) / (log m * log (m+1)) := by
      field_simp
      ring
    _ ≤ (1 / m) * (11 / 10 * log m) / (log m * log (m+1)) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul hd hu (by positivity) (by positivity)) (by positivity)
    _ < _ := by
      field_simp
      linarith

end LagariasGrid

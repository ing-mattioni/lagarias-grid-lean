module

public import LagariasGrid.LagariasBase
public import LagariasGrid.Loss

@[expose] public section

/-!
# One comparison per unit interval

A bound at the integer right endpoints alone implies the mixed-endpoint
grid comparisons with k = 1 and N = 4(m+1). The argument pays separately
for truncation and the change in the elementary factor at the left endpoint.
-/

open Real OMA.LagariasRemainder

namespace LagariasGrid

/-- Natural scale for the signed theta integral. -/
noncomputable def scale (x : ℝ) : ℝ := x ^ (-(1 / 2 : ℝ)) * (log x)⁻¹

theorem scale_pos {x : ℝ} (hx : 74500 ≤ x) : 0 < scale x := by
  exact mul_pos (rpow_pos_of_pos (by linarith : 0 < x) _)
    (inv_pos.mpr (log_pos (by linarith)))

/-- Smaller cutoffs also work. One option is the ceiling of
97 times the square root times the logarithm of the right endpoint. -/
noncomputable def cutoff (x : ℝ) : ℕ := ⌈97 / scale x⌉₊

theorem cutoff_spec {x : ℝ} (hx : 74500 ≤ x) :
    0 < cutoff x ∧ 3 / (2 * (cutoff x : ℝ)) < (155 / 10000 : ℝ) * scale x := by
  have hp := scale_pos hx
  have hg : 97 / scale x ≤ (cutoff x : ℝ) := Nat.le_ceil _
  have hn : (0 : ℝ) < cutoff x := lt_of_lt_of_le (by positivity) hg
  refine ⟨by exact_mod_cast hn, ?_⟩
  apply (div_lt_iff₀ (by positivity : 0 < 2 * (cutoff x : ℝ))).mpr
  linarith only [(div_le_iff₀ hp).mp hg]

/-- Only a sharper right-end estimate is used. It need not already hold
at the other real numbers of the interval. -/
theorem one_cell {m N : ℕ} (hm : 74500 ≤ m) (hlog : 11 ≤ log m)
    (hN : 0 < N) (hcut : 3 / (2 * (N : ℝ)) < (155 / 10000 : ℝ) * scale (m + 1))
    (h : abelTail ((m : ℝ) + 1) < (56 / 25) * scale (m + 1)) :
    gridLeft m N m < gridRight m (m + 1) := by
  have hm' : (74500 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : (74500 : ℝ) ≤ m + 1 := by linarith
  have htail := (finiteUpper_error (H := (m : ℝ) + 1) (by linarith) hN).2
  have hshift := loss hm' hlog
  have hp := scale_pos hx
  have he := cell_eq (m := m) (H := (m : ℝ) + 1) (by linarith)
    ⟨le_add_of_nonneg_right zero_le_one, le_rfl⟩
  unfold gridLeft gridRight
  unfold finiteUpper at htail
  unfold scale at h hcut hp
  linarith only [htail, hcut, h, hshift, he, hp]

/-- Passing back to all real H uses precisely the grid equivalence of H1. -/
theorem via_grid
    (h : RiemannHypothesis → ∀ m : ℕ, 74500 ≤ m →
      gridLeft m (4 * (m + 1)) m < gridRight m (m + 1)) :
    OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3_H3_R1.H2 := by
  apply conditional_grid_iff.mpr
  intro hr m hm
  refine ⟨4 * (m + 1), 1, by omega, by decide, ?_⟩
  intro i hi
  have hi0 : i = 0 := by omega
  simpa only [hi0, Nat.cast_zero, Nat.cast_one, zero_div, div_one, zero_add, add_zero]
    using h hr m hm

end LagariasGrid

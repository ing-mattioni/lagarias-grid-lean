module

public import LagariasGrid.WeightedBounds

@[expose] public section

/-!
# A sharper prime-power allowance at 74500

This file modifies the first-weight estimates of Robin1984 (Jonas Whidden
and contributors, Apache-2.0) in the port by @gearashi in open-math-agents.
See NOTICE.md for the pinned sources. Keep the same critical-zero and
square-kernel estimates. Use the actual lower endpoint for all four root
ratios and bound the cube kernel from above directly. These two changes
replace the coefficient 2 on x^(-2/3) by 15/8.
-/

namespace GridWeights
noncomputable section

/-- Rational comparisons on the full requested ray. -/
theorem grid_root_ratios [Premises] {x : Real} (hx : 74500 <= x) :
    And (x^(-(2 / 15 : Real)) <= 9 / 40)
      (And (x^(-(1 / 12 : Real)) <= 2 / 5)
        (And (x^(-(1 / 6 : Real)) <= 31 / 200)
          (x^(-(7 / 30 : Real)) <= 3 / 40))) := by
  have hxPos : 0 < x := by linarith
  have hTwo : x^(-(2 / 15 : Real)) <= 9 / 40 := by
    apply robin_rpow_neg_div_le_of_pow (a := 2) (d := 15) hxPos (by norm_num) (by omega)
    have hPow : (74500 : Real)^2 <= x^2 := by gcongr
    norm_num at hPow
    norm_num
    nlinarith
  have hTwelve : x^(-(1 / 12 : Real)) <= 2 / 5 := by
    have h := robin_rpow_neg_div_le_of_pow (a := 1) (d := 12) (b := (2 / 5 : Real))
      hxPos (by norm_num) (by omega) (by norm_num; linarith)
    norm_num at h
    exact h
  have hSix : x^(-(1 / 6 : Real)) <= 31 / 200 := by
    have h := robin_rpow_neg_div_le_of_pow (a := 1) (d := 6) (b := (31 / 200 : Real))
      hxPos (by norm_num) (by omega) (by norm_num; linarith)
    norm_num at h
    exact h
  have hThirty : x^(-(7 / 30 : Real)) <= 3 / 40 := by
    apply robin_rpow_neg_div_le_of_pow (a := 7) (d := 30) hxPos (by norm_num) (by omega)
    have hPow : (74500 : Real)^7 <= x^7 := by gcongr
    norm_num at hPow
    norm_num
    linarith
  exact And.intro hTwo (And.intro hTwelve (And.intro hSix hThirty))

variable [D : Premises]

/-- Retain the cube kernel at cost 3/2 and estimate the fifth kernel at
cost 9/32 on the same scale. The three root errors use the remaining 3/32. -/
theorem grid_prime_power_upper {x : Real} (hx : 74500 <= x) :
    robinPrimePowerWeightedTail 1 x <=
      (robinZeroKernel 1 (1 / 2 : Complex) x).re +
        (15 / 8 : Real) * (x^(-(2 / 3 : Real)) * Inv.inv (Real.log x)) := by
  have hxOne : 1 < x := by linarith
  have hLogPos := Real.log_pos hxOne
  have hScale : 0 <= x^(-(2 / 3 : Real)) * Inv.inv (Real.log x) := by positivity
  have hx' : 20000 <= x := by linarith
  have hRatios := grid_root_ratios hx
  have hTwo := robin_root_error_one_normalized (k := 2) (by omega) hx'
    (b := (2 / 5 : Real)) (by norm_num; exact hRatios.2.1)
  have hThree := robin_root_error_one_normalized (k := 3) (by omega) hx'
    (b := (31 / 200 : Real)) (by norm_num; exact hRatios.2.2.1)
  have hFive := robin_root_error_one_normalized (k := 5) (by omega) hx'
    (b := (3 / 40 : Real)) (by norm_num; exact hRatios.2.2.2)
  norm_num at hTwo hThree hFive
  have hFifthPower := robin_scaled_rpow_log_le (r := -(2 / 3 : Real)) hxOne
    (by norm_num : (0 : Real) <= 5 / 4) hRatios.1
  norm_num at hFifthPower
  have hFifth := robinZeroKernel_fifth_one_upper hxOne
  have hCube := robinZeroKernel_third_one_upper hxOne
  have hRoot := (robinPrimePowerWeightedTail_root_bounds (n := 1) (by omega)
    (by linarith : 128 <= x)).2
  unfold robinRootPsiTailUpper at hRoot
  norm_num at hRoot
  linarith only [hScale, hRoot, hCube, hFifth, hFifthPower, hTwo, hThree, hFive]

def gridScalar (x : Real) : Real :=
  (2 + (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) *
      x^(-(1 / 2 : Real)) * Inv.inv (Real.log x) +
    ((Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) - 2) *
      x^(-(1 / 2 : Real)) * Inv.inv ((Real.log x)^2) +
    (8 + 4 * (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) *
      x^(-(1 / 2 : Real)) * Inv.inv ((Real.log x)^3) +
    (15 / 8 : Real) * x^(-(2 / 3 : Real)) * Inv.inv (Real.log x) +
    Real.log (2 * Real.pi) * x^(-(1 : Real)) * Inv.inv (Real.log x)
theorem grid_prime_power_sub_psi_le
    {x : Real} (hx : 74500 <= x) :
    robinPrimePowerWeightedTail 1 x - robinPsiWeightedErrorIntegral 1 x <=
      gridScalar x := by
  have hxOne : 1 < x := by linarith
  have hPower := grid_prime_power_upper hx
  have hHalf := robinZeroKernel_half_one_upper hxOne
  have hPsi := (robinPsiWeightedErrorIntegral_bounds_all (n := 1) (by omega)
    (by linarith : 2 <= x)).1
  have hScalar : robinPsiWeightedErrorScalar 1 x =
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        x^(-(1 / 2 : Real)) *
          (Inv.inv (Real.log x) + Inv.inv ((Real.log x)^2) +
            4 * Inv.inv ((Real.log x)^3)) := by
    unfold robinPsiWeightedErrorScalar
    norm_num
    field_simp [(Real.log_pos hxOne).ne']
  rw [hScalar] at hPsi
  norm_num at hPsi
  unfold gridScalar
  linarith

theorem gridScalar_normalized {H : Real} (hH : 1 < H) :
    gridScalar H = (H^(-(1 / 2 : Real)) * Inv.inv (Real.log H)) *
      ((2 + (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) +
        ((Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) - 2) * Inv.inv (Real.log H) +
        (8 + 4 * (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) * (Inv.inv (Real.log H))^2 +
        (15 / 8 : Real) * H^(-(1 / 6 : Real)) + Real.log (2 * Real.pi) * H^(-(1 / 2 : Real))) := by
  have hHPos : 0 < H := by linarith
  have hThird : H^(-(2 / 3 : Real)) = H^(-(1 / 2 : Real)) * H^(-(1 / 6 : Real)) := by
    rw [<- Real.rpow_add hHPos]
    norm_num
  have hFull : H^(-(1 : Real)) = H^(-(1 / 2 : Real)) * H^(-(1 / 2 : Real)) := by
    rw [<- Real.rpow_add hHPos]
    norm_num
  unfold gridScalar
  rw [hThird, hFull]
  simp only [<- inv_pow]
  ring
theorem gridScalar_lt_56_div_25
    {H : Real} (hH : 74500 <= H) :
    gridScalar H <
      (56 / 25 : Real) * (H^(-(1 / 2 : Real)) * Inv.inv (Real.log H)) := by
  have hHOne : 1 < H := by linarith
  have hHPos : 0 < H := by linarith
  have hLogPos := Real.log_pos hHOne
  have hData := robin_large_height_log_and_powers hH
  have hQ : Inv.inv (Real.log H) <= (5 / 56 : Real) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : Real) < 56 / 5) hData.1
    norm_num only [one_div, inv_div, inv_inv] at h
    exact h
  have hQNonneg : 0 <= Inv.inv (Real.log H) := inv_nonneg.mpr hLogPos.le
  have hQSq : (Inv.inv (Real.log H))^2 <= (5 / 56 : Real)^2 := by gcongr
  have hLogQ : Real.log H * Inv.inv (Real.log H) = 1 := by field_simp
  have hSixth : H^(-(1 / 6 : Real)) <= (87 / 50 : Real) * Inv.inv (Real.log H) := by
    have h := mul_le_mul_of_nonneg_right (robin_log_times_sixth_power_bound hH) hQNonneg
    calc
      _ = (Real.log H * H^(-(1 / 6 : Real))) * Inv.inv (Real.log H) := by
        rw [mul_right_comm, hLogQ, one_mul]
      _ <= _ := h
  have hC := mul_le_mul_of_nonneg_right robin_zero_constant_le_one_twentieth
    (show 0 <= 1 + Inv.inv (Real.log H) + 4 * (Inv.inv (Real.log H))^2 by positivity)
  have hPi := mul_le_mul robin_log_two_pi_upper hData.2.2
    (Real.rpow_nonneg hHPos.le _) (by norm_num : (0 : Real) <= 46 / 25)
  have hPoly :
      (2 + (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) +
        ((Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) - 2) * Inv.inv (Real.log H) +
        (8 + 4 * (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi))) * (Inv.inv (Real.log H))^2 +
        (15 / 8 : Real) * H^(-(1 / 6 : Real)) + Real.log (2 * Real.pi) * H^(-(1 / 2 : Real)) <
          (56 / 25 : Real) := by
    nlinarith
  rw [gridScalar_normalized hHOne]
  have hScalePos : 0 < H^(-(1 / 2 : Real)) * Inv.inv (Real.log H) := by
    exact mul_pos (Real.rpow_pos_of_pos hHPos _) (inv_pos.mpr hLogPos)
  nlinarith [mul_lt_mul_of_pos_left hPoly hScalePos]

/-- Same normalization as the Lagarias step, with a stronger constant. -/
theorem improved_nicolas {H : Real} (hH : 74500 <= H) :
    -nicolasK H < (56 / 25 : Real) * (H^(-(1 / 2 : Real)) * (Real.log H)⁻¹) := by
  rw [robin_theta_tail_eq_psi_sub_prime_power (by linarith : 2 ≤ H), neg_sub]
  exact (grid_prime_power_sub_psi_le hH).trans_lt (gridScalar_lt_56_div_25 hH)

end
end GridWeights

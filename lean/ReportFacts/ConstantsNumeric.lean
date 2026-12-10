import ReportFacts.Constants

/-!
# Numerical values of `𝒞_3` and `𝒞_4` (report, after Proposition `prop:qlower`)

The report states `𝒞_3 = 32π³/(81√3) ≈ 7.07` and `𝒞_4 = 27π⁴/64 ≈ 41.1`.
The closed forms are `ReportFacts.C_three` and `ReportFacts.C_four` in `Constants.lean`.
Here we prove interval bounds that justify the rounding exactly as written:
`7.065 ≤ 𝒞_3 < 7.075` and `41.05 ≤ 𝒞_4 < 41.15`.
We use Mathlib's bounds `3.1415 < π < 3.1416` and `1.732 < √3 < 1.7321` (by squaring).
-/

open Real

namespace ReportFacts

/-- `1.732 < √3 < 1.7321`, by squaring. -/
theorem sqrt_three_bounds : (1.732 : ℝ) < √3 ∧ √3 < 1.7321 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The report's value `𝒞_3 ≈ 7.07`: in fact `7.065 ≤ 𝒞_3 < 7.075`. -/
theorem C_three_approx : (7.065 : ℝ) ≤ C 3 ∧ C 3 < 7.075 := by
  rw [C_three]
  obtain ⟨hs1, hs2⟩ := sqrt_three_bounds
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < 81 * √3 := by positivity
  have hc1 : (3.1415 : ℝ) ^ 3 < π ^ 3 := by gcongr
  have hc2 : π ^ 3 < (3.1416 : ℝ) ^ 3 := by gcongr
  constructor
  · rw [le_div_iff₀ hpos]
    have : (7.065 : ℝ) * (81 * √3) ≤ 7.065 * (81 * 1.7321) := by gcongr
    linarith
  · rw [div_lt_iff₀ hpos]
    have : (7.075 : ℝ) * (81 * 1.732) ≤ 7.075 * (81 * √3) := by gcongr
    linarith

/-- The report's value `𝒞_4 ≈ 41.1`: in fact `41.05 ≤ 𝒞_4 < 41.15`. -/
theorem C_four_approx : (41.05 : ℝ) ≤ C 4 ∧ C 4 < 41.15 := by
  rw [C_four]
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hc1 : (3.1415 : ℝ) ^ 4 < π ^ 4 := by gcongr
  have hc2 : π ^ 4 < (3.1416 : ℝ) ^ 4 := by gcongr
  constructor <;> linarith

end ReportFacts

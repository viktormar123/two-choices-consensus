import Mathlib

/-!
# Closed forms of the constant `𝒞_q` (report, Proposition `prop:qlower`)

The report defines `𝒞_q := (q-1)^(q-1) * (π / (q * sin (π / q)))^q` and states
`𝒞_2 = π²/4`, `𝒞_3 = 32π³/(81√3)` and `𝒞_4 = 27π⁴/64`.
-/

open Real

namespace ReportFacts

/-- The constant `𝒞_q` of Proposition `prop:qlower`. -/
noncomputable def C (q : ℕ) : ℝ :=
  ((q : ℝ) - 1) ^ (q - 1) * (π / (q * sin (π / q))) ^ q

theorem C_two : C 2 = π ^ 2 / 4 := by
  simp only [C]
  norm_num [sin_pi_div_two]
  ring

theorem C_three : C 3 = 32 * π ^ 3 / (81 * √3) := by
  simp only [C]
  norm_num [sin_pi_div_three]
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  field_simp
  ring_nf
  rw [hs]
  norm_num

theorem C_four : C 4 = 27 * π ^ 4 / 64 := by
  simp only [C]
  norm_num [sin_pi_div_four]
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h4 : √2 ^ 4 = 4 := by rw [show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, hs]; norm_num
  field_simp
  ring_nf
  rw [h4]
  ring

end ReportFacts

import Mathlib

/-!
# Deterministic steps in the proof of Lemma `lem:supportincrement`

With `J = m + b`:
* `drift_low`: `(m-b)² - J(m-8b) - J(m-b)²/n ≥ 4mb` once `J(m-b)²/n ≤ mb` (the low-`D_t` drift);
* `drift_tilted`: `(1 - J/n)(m+20b)² - J² ≥ 30mb` once `J(m+20b)²/n ≤ 8mb` (the drift under `Q`);
* `exit_by`: `n·𝔼Δ ≥ 4mb` and `h ≥ n/m` give `h·𝔼Δ ≥ 4b`;
* `tail_exponent`: `b ≥ α√(mℓ)` gives `2e^{-b²/(100m)} ≤ 2n^{-α²/100}` with `ℓ = log n`;
* `witness_failure`: if the groups in `I` hold at least `8n/17` agents, each fewer than `J`, and each succeeds with
  probability at least `n^{-1/4}`, then `∏_{i∈I}(1-p_i) ≤ exp(-8n^{3/4}/(17J))`.
-/

open Real Finset

namespace ReportFacts

theorem drift_low {m b n : ℝ}
    (hsmall : (m + b) * (m - b) ^ 2 / n ≤ m * b) :
    4 * m * b ≤ (m - b) ^ 2 - (m + b) * (m - 8 * b) - (m + b) * (m - b) ^ 2 / n := by
  nlinarith [sq_nonneg b]

theorem drift_tilted {m b n : ℝ} (hn : 0 < n)
    (hsmall : (m + b) * (m + 20 * b) ^ 2 / n ≤ 8 * m * b) :
    30 * m * b ≤ (1 - (m + b) / n) * (m + 20 * b) ^ 2 - (m + b) ^ 2 := by
  have e : (1 - (m + b) / n) * (m + 20 * b) ^ 2 = (m + 20 * b) ^ 2 - (m + b) * (m + 20 * b) ^ 2 / n := by
    field_simp
  rw [e]
  nlinarith [sq_nonneg b]

theorem exit_by {m b n h E : ℝ} (hm : 0 < m) (hn : 0 < n) (hE : 4 * m * b ≤ n * E) (hb : 0 ≤ b)
    (hh : n / m ≤ h) : 4 * b ≤ h * E := by
  have hE0 : 0 ≤ E := by
    have : 0 ≤ n * E := le_trans (by positivity) hE
    exact (mul_nonneg_iff_of_pos_left hn).1 this
  calc 4 * b = n / m * (4 * m * b / n) := by field_simp
    _ ≤ n / m * E := by
        gcongr
        rw [div_le_iff₀ hn]; linarith
    _ ≤ h * E := mul_le_mul_of_nonneg_right hh hE0

theorem tail_exponent {α m b n : ℝ} (hm : 0 < m) (hn : 0 < n) (hlog : 0 ≤ log n)
    (hb : α * √(m * log n) ≤ b) (hα : 0 ≤ α) :
    2 * exp (-(b ^ 2 / (100 * m))) ≤ 2 * n ^ (-(α ^ 2 / 100)) := by
  rw [rpow_def_of_pos hn]
  gcongr
  have h1 : α ^ 2 * (m * log n) ≤ b ^ 2 := by
    have h0 : 0 ≤ α * √(m * log n) := by positivity
    have := pow_le_pow_left₀ h0 hb 2
    rwa [mul_pow, sq_sqrt (by positivity)] at this
  rw [mul_neg, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  nlinarith

theorem witness_failure {ι : Type*} (I : Finset ι) (s p : ι → ℝ) {n J : ℝ} (hn : 0 < n) (hJ : 0 < J)
    (hmass : 8 * n / 17 ≤ ∑ i ∈ I, s i) (hs : ∀ i ∈ I, s i ≤ J)
    (hp : ∀ i ∈ I, n ^ (-(1 / 4 : ℝ)) ≤ p i) (hp1 : ∀ i ∈ I, p i ≤ 1) :
    ∏ i ∈ I, (1 - p i) ≤ exp (-(8 * n ^ (3 / 4 : ℝ) / (17 * J))) := by
  -- At least `8n/(17J)` groups.
  have hcard : 8 * n / (17 * J) ≤ I.card := by
    have : ∑ i ∈ I, s i ≤ I.card * J := by
      calc ∑ i ∈ I, s i ≤ ∑ _i ∈ I, J := sum_le_sum hs
        _ = I.card * J := by rw [sum_const, nsmul_eq_mul]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hq : ∏ i ∈ I, (1 - p i) ≤ ∏ _i ∈ I, exp (-(n ^ (-(1 / 4 : ℝ)))) := by
    refine prod_le_prod₀ (fun i hi => by linarith [hp1 i hi]) fun i hi => ?_
    calc 1 - p i ≤ 1 - n ^ (-(1 / 4 : ℝ)) := by linarith [hp i hi]
      _ ≤ exp (-(n ^ (-(1 / 4 : ℝ)))) := by
          have := add_one_le_exp (-(n ^ (-(1 / 4 : ℝ)))); linarith
  refine hq.trans ?_
  rw [prod_const, ← exp_nat_mul]
  refine exp_le_exp.2 ?_
  have hpow : n ^ (3 / 4 : ℝ) = n * n ^ (-(1 / 4 : ℝ)) := by
    rw [show (3 / 4 : ℝ) = 1 + -(1 / 4) by norm_num, rpow_add hn, rpow_one]
  have hq0 : 0 < n ^ (-(1 / 4 : ℝ)) := rpow_pos_of_pos hn _
  rw [hpow, mul_neg, neg_le_neg_iff]
  calc 8 * (n * n ^ (-(1 / 4 : ℝ))) / (17 * J) = 8 * n / (17 * J) * n ^ (-(1 / 4 : ℝ)) := by ring
    _ ≤ I.card * n ^ (-(1 / 4 : ℝ)) := mul_le_mul_of_nonneg_right hcard hq0.le

end ReportFacts

import ReportFacts.CompletionFacts

/-!
# The change of measure in the proof of Lemma `lem:supportincrement`

The proof raises the birth probability of each Bernoulli trial from `ψ₀` to `ψ₁` and lower-bounds
`P(𝒜) ≥ Q(𝒜)² / 𝔼_P[(dQ/dP)²]`.

* `bernoulli_second_moment`: for independent trials with probabilities `ψ₀ i` under `P` and `ψ₁ i` under `Q`,
  `𝔼_P[(dQ/dP)²] = ∏_i (1 + (ψ₁ i - ψ₀ i)²/(ψ₀ i (1 - ψ₀ i)))`. An unchanged trial contributes the factor `1`.
* `change_of_measure_lower`: if each changed trial has `|ψ₁ - ψ₀| ≤ e` and `ψ₀(1 - ψ₀) ≥ v`, then
  `P(𝒜) ≥ Q(𝒜)² · exp(-N e²/v)`.
* `supportincrement_change`: the report's numbers. At most `2n²/m` trials, `1 - ψ₀ ≥ 1/2`, `ψ₀ ≥ (0.9m/n)²`,
  `ψ₁ - ψ₀ ≤ 80mb/n²`, `Q(𝒜) ≥ 1/2` and `b² ≤ 4α²m ℓ` with `α = 10⁻⁴` give `P(𝒜) ≥ ¼ e^{-0.004 ℓ}`, and
  this is `≥ n^{-1/4}` once `n ≥ 4⁵`.
-/

open Real Finset

namespace ReportFacts

/-- The probability of the outcome `ω` of independent Bernoulli trials with success probabilities `ψ i`. -/
noncomputable def bw {N : ℕ} (ψ : Fin N → ℝ) (ω : Fin N → Bool) : ℝ :=
  ∏ i, if ω i then ψ i else 1 - ψ i

lemma bw_pos {N : ℕ} {ψ : Fin N → ℝ} (h0 : ∀ i, 0 < ψ i) (h1 : ∀ i, ψ i < 1) (ω : Fin N → Bool) :
    0 < bw ψ ω :=
  prod_pos fun i _ => by split_ifs <;> linarith [h0 i, h1 i]

/-- **Second moment of the likelihood ratio** for independent Bernoulli trials. -/
theorem bernoulli_second_moment {N : ℕ} (ψ₀ ψ₁ : Fin N → ℝ) (h0 : ∀ i, 0 < ψ₀ i) (h1 : ∀ i, ψ₀ i < 1) :
    ∑ ω, bw ψ₁ ω ^ 2 / bw ψ₀ ω = ∏ i, (1 + (ψ₁ i - ψ₀ i) ^ 2 / (ψ₀ i * (1 - ψ₀ i))) := by
  let f : Fin N → Bool → ℝ := fun i b =>
    (if b then ψ₁ i else 1 - ψ₁ i) ^ 2 / (if b then ψ₀ i else 1 - ψ₀ i)
  have hterm : ∀ ω : Fin N → Bool, bw ψ₁ ω ^ 2 / bw ψ₀ ω = ∏ i, f i (ω i) := fun ω => by
    simp only [bw, f, ← prod_pow, ← prod_div_distrib]
  calc ∑ ω, bw ψ₁ ω ^ 2 / bw ψ₀ ω = ∑ ω : Fin N → Bool, ∏ i, f i (ω i) :=
        sum_congr rfl fun ω _ => hterm ω
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum f).symm
    _ = _ := prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [f, ite_true, Bool.false_eq_true, ite_false]
  exact second_moment_factor (h0 i) (h1 i)

/-- **Change of measure.** With at most `e` change per trial and `ψ₀(1-ψ₀) ≥ v`,
`P(𝒜) ≥ Q(𝒜)² · exp(-N e²/v)`. -/
theorem change_of_measure_lower {N : ℕ} (ψ₀ ψ₁ : Fin N → ℝ) (h0 : ∀ i, 0 < ψ₀ i) (h1 : ∀ i, ψ₀ i < 1)
    {e v : ℝ} (hv : 0 < v) (he : ∀ i, |ψ₁ i - ψ₀ i| ≤ e) (hvar : ∀ i, v ≤ ψ₀ i * (1 - ψ₀ i))
    (A : Finset (Fin N → Bool)) :
    (∑ ω ∈ A, bw ψ₁ ω) ^ 2 * exp (-(N * (e ^ 2 / v))) ≤ ∑ ω ∈ A, bw ψ₀ ω := by
  have hp := bw_pos h0 h1
  have hcs := prob_ge_of_change (bw ψ₀) (bw ψ₁) hp A
  rw [bernoulli_second_moment ψ₀ ψ₁ h0 h1] at hcs
  have hfac : ∏ i, (1 + (ψ₁ i - ψ₀ i) ^ 2 / (ψ₀ i * (1 - ψ₀ i))) ≤ exp (N * (e ^ 2 / v)) := by
    calc ∏ i, (1 + (ψ₁ i - ψ₀ i) ^ 2 / (ψ₀ i * (1 - ψ₀ i)))
        ≤ ∏ _i : Fin N, exp (e ^ 2 / v) := by
          refine prod_le_prod₀ (fun i _ => by
            have : 0 < ψ₀ i * (1 - ψ₀ i) := mul_pos (h0 i) (by linarith [h1 i])
            positivity) fun i _ => ?_
          have hpos : 0 < ψ₀ i * (1 - ψ₀ i) := mul_pos (h0 i) (by linarith [h1 i])
          refine (add_one_le_exp _).trans' (by rw [add_comm]) |>.trans (exp_le_exp.2 ?_)
          have hsq : (ψ₁ i - ψ₀ i) ^ 2 ≤ e ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (he i) 2
          calc (ψ₁ i - ψ₀ i) ^ 2 / (ψ₀ i * (1 - ψ₀ i)) ≤ e ^ 2 / (ψ₀ i * (1 - ψ₀ i)) :=
                div_le_div_of_nonneg_right hsq hpos.le
            _ ≤ e ^ 2 / v := div_le_div_of_nonneg_left (sq_nonneg e) hv (hvar i)
      _ = exp (N * (e ^ 2 / v)) := by
          rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul]
  have hS : 0 ≤ ∑ ω ∈ A, bw ψ₀ ω := sum_nonneg fun ω _ => (hp ω).le
  have hE : 0 < exp (-(N * (e ^ 2 / v))) := exp_pos _
  calc (∑ ω ∈ A, bw ψ₁ ω) ^ 2 * exp (-(N * (e ^ 2 / v)))
      ≤ (∑ ω ∈ A, bw ψ₀ ω) * exp (N * (e ^ 2 / v)) * exp (-(N * (e ^ 2 / v))) :=
        mul_le_mul_of_nonneg_right (hcs.trans (mul_le_mul_of_nonneg_left hfac hS)) hE.le
    _ = ∑ ω ∈ A, bw ψ₀ ω := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- **The numbers in the proof of Lemma `lem:supportincrement`.** At most `2n²/m` trials, each with
`(0.9m/n)² ≤ ψ₀ ≤ 1/2` and `|ψ₁ - ψ₀| ≤ 80mb/n²`, `Q(𝒜) ≥ 1/2` and `b² ≤ 4α²mℓ` with `α = 10⁻⁴` give
`P(𝒜) ≥ ¼·e^{-0.004ℓ}`. -/
theorem supportincrement_change {N : ℕ} (ψ₀ ψ₁ : Fin N → ℝ) {m n b ℓ : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hψ0 : ∀ i, (0.9 * m / n) ^ 2 ≤ ψ₀ i) (hψ0' : ∀ i, ψ₀ i ≤ 1 / 2)
    (hψ1 : ∀ i, |ψ₁ i - ψ₀ i| ≤ 80 * m * b / n ^ 2) (hN : (N : ℝ) ≤ 2 * n ^ 2 / m)
    (hb : b ^ 2 ≤ 4 * (10 ^ (-4 : ℝ)) ^ 2 * m * ℓ) (A : Finset (Fin N → Bool))
    (hQ : 1 / 2 ≤ ∑ ω ∈ A, bw ψ₁ ω) :
    1 / 4 * exp (-(0.004 * ℓ)) ≤ ∑ ω ∈ A, bw ψ₀ ω := by
  have hq : (0 : ℝ) < (0.9 * m / n) ^ 2 := by positivity
  have h0 : ∀ i, 0 < ψ₀ i := fun i => hq.trans_le (hψ0 i)
  have h1 : ∀ i, ψ₀ i < 1 := fun i => by linarith [hψ0' i]
  set v : ℝ := 0.405 * m ^ 2 / n ^ 2
  have hv : 0 < v := by positivity
  have hvar : ∀ i, v ≤ ψ₀ i * (1 - ψ₀ i) := fun i => by
    have e1 : v = (0.9 * m / n) ^ 2 * (1 / 2) := by simp only [v]; field_simp; norm_num
    rw [e1]
    exact mul_le_mul (hψ0 i) (by linarith [hψ0' i]) (by norm_num) (h0 i).le
  have hcm := change_of_measure_lower ψ₀ ψ₁ h0 h1 hv hψ1 hvar A
  -- `N e²/v ≤ 0.004 ℓ`.
  have hev : (80 * m * b / n ^ 2) ^ 2 / v = 6400 / 0.405 * b ^ 2 / n ^ 2 := by
    simp only [v]; field_simp; ring
  have hexp : (N : ℝ) * ((80 * m * b / n ^ 2) ^ 2 / v) ≤ 0.004 * ℓ := by
    rw [hev]
    have hα : (10 : ℝ) ^ (-4 : ℝ) = 1 / 10000 := by
      rw [rpow_neg (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num
    rw [hα] at hb
    have hb2 : 0 ≤ 6400 / 0.405 * b ^ 2 / n ^ 2 := by positivity
    calc (N : ℝ) * (6400 / 0.405 * b ^ 2 / n ^ 2) ≤ 2 * n ^ 2 / m * (6400 / 0.405 * b ^ 2 / n ^ 2) :=
          mul_le_mul_of_nonneg_right hN hb2
      _ = 12800 / 0.405 * (b ^ 2 / m) := by field_simp; ring
      _ ≤ 12800 / 0.405 * (4 * (1 / 10000) ^ 2 * ℓ) := by
          gcongr
          rw [div_le_iff₀ hm]; linarith
      _ ≤ 0.004 * ℓ := by
          have hℓ : 0 ≤ ℓ := by
            have : 0 ≤ b ^ 2 := sq_nonneg b
            nlinarith
          nlinarith
  have hQ2 : 1 / 4 ≤ (∑ ω ∈ A, bw ψ₁ ω) ^ 2 := by nlinarith
  calc 1 / 4 * exp (-(0.004 * ℓ)) ≤ (∑ ω ∈ A, bw ψ₁ ω) ^ 2 * exp (-(N * ((80 * m * b / n ^ 2) ^ 2 / v))) :=
        mul_le_mul hQ2 (exp_le_exp.2 (by linarith)) (exp_pos _).le (by positivity)
    _ ≤ ∑ ω ∈ A, bw ψ₀ ω := hcm

/-- `¼·e^{-0.004 log n} ≥ n^{-1/4}` once `n ≥ 4⁵`. -/
theorem quarter_exp_ge {n : ℝ} (hn : 1024 ≤ n) : n ^ (-(1 / 4 : ℝ)) ≤ 1 / 4 * exp (-(0.004 * log n)) := by
  have hn0 : 0 < n := by linarith
  rw [rpow_def_of_pos hn0]
  have hlog : 10 * log 2 ≤ log n := by
    rw [← log_rpow (by norm_num), show (2 : ℝ) ^ (10 : ℝ) = 1024 by norm_num]
    exact log_le_log (by norm_num) hn
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  -- `exp(-ℓ/4) ≤ ¼ exp(-0.004ℓ)` iff `log 4 ≤ 0.246 ℓ`.
  have key : log 4 + -(0.004 * log n) - log n * -(1 / 4) ≥ 0 := by rw [h4]; nlinarith
  rw [show (1 / 4 : ℝ) * exp (-(0.004 * log n)) = exp (-log 4 + -(0.004 * log n)) by
    rw [exp_add, exp_neg (log 4), exp_log (by norm_num)]; ring]
  exact exp_le_exp.2 (by linarith)

end ReportFacts

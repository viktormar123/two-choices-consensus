import ReportFacts.TiltSplit

/-!
# Lemma `lem:tilt`: the bulk does not fall far below its center

This is the discrete form of the bulk paragraph of the proof of Lemma `lem:tilt`. Let `y_t` be the center of the
chosen group and `ζ = y - B` the gap of the bulk below it. The report bounds `𝔼[h(ζ)]` with `h(x) = x₊²` by
Gronwall and then the mean killing rate by Cauchy–Schwarz, and prices the killing by Jensen's inequality.
Here the same three steps are done in one backward induction. With a potential
`ψ_t(B) = α_t·h(y_t - B) + β_t` we show that one round of the bulk satisfies

`sv^e·𝔼[𝟙{no negative bulk}·e^{-ψ_{t+1}(B')}] ≥ e^{-ψ_t(B)} - (ba + ea')²/2`

(`bulk_round`). Jensen's inequality gives `𝔼 e^{-ψ} ≥ e^{-𝔼ψ}`, the drift computation bounds
`𝔼 h(y_{t+1} - B') ≤ (1 + 6M/n)·h(y_t - B) + (M/n)(w² + 31M)` (the report's `C_5` step), and the
kill term is `-e·log sv ≤ (2M/n)·(C₁ + 2w) + (2M/(nw))·h` (the report's `(d - 2B)₊ ≤ C₁ + w + 2ζ₊`, with
`2ζ₊ ≤ ζ₊²/w + w` in place of Cauchy–Schwarz). `bulk_real` is the arithmetic.
-/

open Real

namespace ReportFacts.Tilt

/-- The one-sided square `h(x) = (max x 0)²`. -/
noncomputable def hsq (x : ℝ) : ℝ := max x 0 ^ 2

lemma hsq_nonneg (x : ℝ) : 0 ≤ hsq x := sq_nonneg _

/-- `h(ζ - Δ) ≤ h(ζ) - 2ζ₊Δ + Δ²`. -/
lemma hsq_sub_le (ζ Δ : ℝ) : hsq (ζ - Δ) ≤ hsq ζ - 2 * max ζ 0 * Δ + Δ ^ 2 := by
  unfold hsq
  rcases le_total ζ 0 with h1 | h1 <;> rcases le_total (ζ - Δ) 0 with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; nlinarith [sq_nonneg Δ]
  · rw [max_eq_right h1, max_eq_left h2]; nlinarith
  · rw [max_eq_left h1, max_eq_right h2]; nlinarith [sq_nonneg (ζ - Δ)]
  · rw [max_eq_left h1, max_eq_left h2]; nlinarith

section arith

variable {n M : ℝ}

lemma arith_mU {m X : ℝ} (hn : 0 < n) (hM : 0 ≤ M) (hm : n - M ≤ m) (hm' : m ≤ n) (hX0 : 0 ≤ X)
    (hX : X ≤ M ^ 2) :
    X / n - M ^ 3 / n ^ 2 ≤ m * (X / n ^ 2) ∧ m * (X / n ^ 2) ≤ M ^ 2 / n := by
  have hn2 : 0 < n ^ 2 := by positivity
  constructor
  · have h1 : (n - M) * (X / n ^ 2) ≤ m * (X / n ^ 2) := mul_le_mul_of_nonneg_right hm (by positivity)
    have e1 : (n - M) * (X / n ^ 2) = X / n - M * X / n ^ 2 := by field_simp
    have e2 : M * X / n ^ 2 ≤ M ^ 3 / n ^ 2 := by
      apply div_le_div_of_nonneg_right _ hn2.le
      calc M * X ≤ M * M ^ 2 := mul_le_mul_of_nonneg_left hX hM
        _ = M ^ 3 := by ring
    linarith
  · calc m * (X / n ^ 2) ≤ n * (M ^ 2 / n ^ 2) :=
          mul_le_mul hm' (div_le_div_of_nonneg_right hX hn2.le) (by positivity) hn.le
      _ = M ^ 2 / n := by field_simp

lemma arith_mZ {mZ sv E B a pk : ℝ} (hn : 0 < n) (hM : 0 ≤ M) (hsv : 1 / 2 ≤ sv) (hsv1 : sv ≤ 1)
    (hsv' : 1 - sv ≤ 2 * M / n) (hmZsv : mZ * sv = E * (a * pk)) (hmZ0 : 0 ≤ mZ) (hE : 0 ≤ E)
    (hapk : a * pk ≤ 2 * B / n) (hEB : E * B ≤ M ^ 2) :
    mZ ≤ 4 * M ^ 2 / n ∧ mZ ≤ 2 * B * E / n + 8 * M ^ 3 / n ^ 2 := by
  have h1 : mZ * sv ≤ 2 * B * E / n := by
    rw [hmZsv]
    calc E * (a * pk) ≤ E * (2 * B / n) := mul_le_mul_of_nonneg_left hapk hE
      _ = 2 * B * E / n := by ring
  have h2 : 2 * B * E / n ≤ 2 * M ^ 2 / n := by
    apply div_le_div_of_nonneg_right _ hn.le; linarith
  have h3 : mZ * (1 / 2) ≤ mZ * sv := mul_le_mul_of_nonneg_left hsv hmZ0
  have h4 : mZ ≤ 4 * M ^ 2 / n := by
    have : 4 * M ^ 2 / n = 2 * (2 * M ^ 2 / n) := by ring
    linarith
  refine ⟨h4, ?_⟩
  have h5 : mZ * (1 - sv) ≤ 4 * M ^ 2 / n * (2 * M / n) := mul_le_mul h4 hsv' (by linarith) (by positivity)
  have e : 4 * M ^ 2 / n * (2 * M / n) = 8 * M ^ 3 / n ^ 2 := by field_simp; ring
  have : mZ = mZ * sv + mZ * (1 - sv) := by ring
  linarith

lemma arith_center {y y₁ Y : ℝ} (hn : 0 < n) (hM : 1 ≤ M) (hnM : 100 * M ^ 3 ≤ n)
    (hy₁ : |y₁ - y - Y| ≤ 5 * M ^ 3 / n ^ 2) (hY : |Y| ≤ M ^ 2 / n) :
    y₁ - y ≤ Y + 5 * M ^ 3 / n ^ 2 ∧ (y₁ - y) ^ 2 ≤ M ^ 2 / n := by
  have hn2 : 0 < n ^ 2 := by positivity
  have hM0 : 0 < M := by linarith
  have hM3 : M ^ 2 ≤ M ^ 3 := by
    rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg M) hM
  have h5 : 5 * M ^ 3 / n ^ 2 ≤ M ^ 2 / n := by
    rw [div_le_div_iff₀ hn2 hn]
    have : 5 * M ^ 3 * n ≤ M ^ 2 * n ^ 2 := by
      have : 5 * M ≤ n := by nlinarith
      calc 5 * M ^ 3 * n = M ^ 2 * (5 * M) * n := by ring
        _ ≤ M ^ 2 * n * n := by gcongr
        _ = M ^ 2 * n ^ 2 := by ring
    linarith
  obtain ⟨a1, a2⟩ := abs_le.1 hy₁
  obtain ⟨b1, b2⟩ := abs_le.1 hY
  refine ⟨by linarith, ?_⟩
  have e2 : 2 * M ^ 2 / n = M ^ 2 / n + M ^ 2 / n := by ring
  have hδ : |y₁ - y| ≤ 2 * M ^ 2 / n := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : (y₁ - y) ^ 2 ≤ (2 * M ^ 2 / n) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
  have e : (2 * M ^ 2 / n) ^ 2 = M ^ 2 / n * (4 * M ^ 2 / n) := by field_simp; ring
  have h4 : 4 * M ^ 2 / n ≤ 1 := by rw [div_le_one hn]; nlinarith
  have : M ^ 2 / n * (4 * M ^ 2 / n) ≤ M ^ 2 / n := by
    have : 0 ≤ M ^ 2 / n := by positivity
    calc M ^ 2 / n * (4 * M ^ 2 / n) ≤ M ^ 2 / n * 1 := mul_le_mul_of_nonneg_left h4 this
      _ = _ := mul_one _
  linarith

/-- The drift term: `-2ζ₊·(mean change of the gap) ≤ ((4M + M)h + Mw²)/n + (14M³/n²)(h + 1)`. -/
lemma arith_drift {ζ zp y B d w mean : ℝ} (hn : 0 < n) (hM : 0 ≤ M) (hzp : zp = max ζ 0)
    (hζ : ζ = y - B) (hy0 : 0 ≤ y) (hyM : y ≤ M) (hd0 : 0 ≤ d) (hw : 0 ≤ w)
    (hmean : -(ζ * (y + B - d) + y * w) / n - 14 * M ^ 3 / n ^ 2 ≤ mean) :
    -(2 * zp * mean) ≤ (4 * M * zp ^ 2 + M * (zp ^ 2 + w ^ 2)) / n + 14 * M ^ 3 / n ^ 2 * (zp ^ 2 + 1) := by
  have hzp0 : 0 ≤ zp := hzp ▸ le_max_right _ _
  have hzz : zp * ζ = zp ^ 2 := by
    rw [hzp]; rcases le_total ζ 0 with h1 | h1
    · rw [max_eq_right h1]; ring
    · rw [max_eq_left h1]; ring
  have hA : 2 * (zp * ζ * (y + B - d)) ≤ 4 * M * zp ^ 2 := by
    rw [hzz]
    rcases le_total ζ 0 with h1 | h1
    · have : zp = 0 := hzp ▸ max_eq_right h1
      rw [this]; norm_num
    · have : y + B - d ≤ 2 * M := by linarith
      have := mul_le_mul_of_nonneg_left this (sq_nonneg zp)
      linarith
  have hB : 2 * zp * (y * w) ≤ M * (zp ^ 2 + w ^ 2) := by
    have h1 : 2 * zp * w ≤ zp ^ 2 + w ^ 2 := by nlinarith [sq_nonneg (zp - w)]
    have h2 : y * (2 * zp * w) ≤ y * (zp ^ 2 + w ^ 2) := mul_le_mul_of_nonneg_left h1 hy0
    have h3 : y * (zp ^ 2 + w ^ 2) ≤ M * (zp ^ 2 + w ^ 2) := mul_le_mul_of_nonneg_right hyM (by positivity)
    linarith [show 2 * zp * (y * w) = y * (2 * zp * w) by ring]
  have h1 : -(2 * zp * mean) ≤ 2 * zp * ((ζ * (y + B - d) + y * w) / n + 14 * M ^ 3 / n ^ 2) := by
    have := mul_le_mul_of_nonneg_left hmean (by linarith : (0 : ℝ) ≤ 2 * zp)
    have e : 2 * zp * (-(ζ * (y + B - d) + y * w) / n - 14 * M ^ 3 / n ^ 2)
        = -(2 * zp * ((ζ * (y + B - d) + y * w) / n + 14 * M ^ 3 / n ^ 2)) := by ring
    linarith
  have e2 : 2 * zp * ((ζ * (y + B - d) + y * w) / n + 14 * M ^ 3 / n ^ 2)
      = (2 * (zp * ζ * (y + B - d)) + 2 * zp * (y * w)) / n + 14 * M ^ 3 / n ^ 2 * (2 * zp) := by
    field_simp
  have h3 : (2 * (zp * ζ * (y + B - d)) + 2 * zp * (y * w)) / n
      ≤ (4 * M * zp ^ 2 + M * (zp ^ 2 + w ^ 2)) / n :=
    div_le_div_of_nonneg_right (by linarith) hn.le
  have h4 : 14 * M ^ 3 / n ^ 2 * (2 * zp) ≤ 14 * M ^ 3 / n ^ 2 * (zp ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (zp - 1)]) (by positivity)
  linarith

/-- The kill term: `-E·log(1 - a(1-π)) ≤ (2M/n)(C₁ + 2w) + (2M/(nw))·ζ₊²`. -/
lemma arith_kill {E a pk d B C₁ w zp ζ y D : ℝ} (hn : 0 < n) (hM : 0 ≤ M) (hE : 0 ≤ E) (hEM : E ≤ M)
    (ha0 : 0 ≤ a) (haDn : a ≤ d / n) (ha2 : a ≤ 1 / 2) (hpk : pk = min 1 (2 * B / d)) (hd : d = D + w)
    (hw : 1 ≤ w) (hDy : D ≤ y + C₁) (hy0 : 0 ≤ y) (hζ : ζ = y - B) (hzp : zp = max ζ 0)
    (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B) (hd1 : 0 < d) :
    -E * log (1 - a * (1 - pk)) ≤ 2 * M / n * (C₁ + 2 * w) + 2 * M / (n * w) * zp ^ 2 := by
  have hzp0 : 0 ≤ zp := hzp ▸ le_max_right _ _
  have hpk0 : 0 ≤ pk := hpk ▸ le_min zero_le_one (by positivity)
  have hpk1 : pk ≤ 1 := hpk ▸ min_le_left _ _
  have hx0 : 0 ≤ a * (1 - pk) := mul_nonneg ha0 (by linarith)
  have hx1 : a * (1 - pk) ≤ 1 / 2 := by nlinarith
  have hsv0 : 0 < 1 - a * (1 - pk) := by linarith
  have hlog : -log (1 - a * (1 - pk)) ≤ 2 * (a * (1 - pk)) := by
    have := one_sub_inv_le_log_of_pos hsv0
    have hinv : (1 - a * (1 - pk))⁻¹ ≤ 1 + 2 * (a * (1 - pk)) := by
      rw [inv_le_iff_one_le_mul₀ hsv0]; nlinarith
    linarith
  have hdpk : d * (1 - pk) ≤ max (d - 2 * B) 0 := by
    rcases le_total 1 (2 * B / d) with h1 | h1
    · have : pk = 1 := hpk ▸ min_eq_left h1
      rw [this]; simp
    · have : pk = 2 * B / d := hpk ▸ min_eq_right h1
      rw [this, mul_sub, mul_one, mul_div_cancel₀ _ hd1.ne']
      exact le_max_left _ _
  have hmax : max (d - 2 * B) 0 ≤ C₁ + w + 2 * zp := by
    have : ζ ≤ zp := hzp ▸ le_max_left _ _
    apply max_le <;> linarith
  have hx : a * (1 - pk) ≤ (C₁ + w + 2 * zp) / n := by
    calc a * (1 - pk) ≤ d / n * (1 - pk) := mul_le_mul_of_nonneg_right haDn (by linarith)
      _ = d * (1 - pk) / n := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (hdpk.trans hmax) hn.le
  have h2zp : 2 * zp ≤ zp ^ 2 / w + w := by
    rw [div_add' _ _ _ (by linarith), le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (zp - w)]
  have hE2 : -E * log (1 - a * (1 - pk)) ≤ E * (2 * ((C₁ + w + 2 * zp) / n)) := by
    have : -log (1 - a * (1 - pk)) ≤ 2 * ((C₁ + w + 2 * zp) / n) := by linarith
    have := mul_le_mul_of_nonneg_left this hE
    linarith [show -E * log (1 - a * (1 - pk)) = E * -log (1 - a * (1 - pk)) by ring]
  have hEM' : E * (2 * ((C₁ + w + 2 * zp) / n)) ≤ M * (2 * ((C₁ + w + 2 * zp) / n)) :=
    mul_le_mul_of_nonneg_right hEM (by positivity)
  have e : 2 * M / n * (C₁ + 2 * w) + 2 * M / (n * w) * zp ^ 2
      = M * (2 * ((C₁ + w + (zp ^ 2 / w + w)) / n)) := by
    field_simp; ring
  have hmono : M * (2 * ((C₁ + w + 2 * zp) / n)) ≤ M * (2 * ((C₁ + w + (zp ^ 2 / w + w)) / n)) := by
    apply mul_le_mul_of_nonneg_left _ hM
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  linarith

end arith

/-- **The arithmetic of one bulk round.** `B, E` are the bulk and the excess, `y, y₁` the center at times
`t, t+1`, `D` the deterministic collision statistic `D̄_t`, `d = D + w` the schedule, `m = n - J` the number of
outsiders used, `a` the leave probability, `pk = min(1, 2B/d)` the charge probability, `sv = 1 - a(1-pk)`, and
`mU, mX, mZ` the means of the bulk gains, bulk losses and charged excess losses. -/
theorem bulk_real {n M w C₁ y y₁ D B E m a pk sv mU mX mZ α α' β β' : ℝ} (hn : 0 < n) (hM1 : 1 ≤ M)
    (hw : 1 ≤ w) (hwM : w ≤ M) (hB : 0 ≤ B) (hE : 0 ≤ E) (hj : B + E ≤ M) (hy0 : 0 ≤ y) (hyM : y ≤ M)
    (hD0 : 0 ≤ D) (hDM : D ≤ M) (hDy : D ≤ y + C₁) (hC₁ : 0 ≤ C₁)
    (hy₁ : |y₁ - y - y * (y - D) / n| ≤ 5 * M ^ 3 / n ^ 2) (hm : n - M ≤ m) (hm' : m ≤ n)
    (hnM : 100 * M ^ 3 ≤ n) (ha : a = (D + w) / n - (B + E) ^ 2 / n ^ 2) (ha0 : 0 ≤ a)
    (hpk : pk = min 1 (2 * B / (D + w))) (hsv : sv = 1 - a * (1 - pk))
    (hmU : mU = m * ((B ^ 2 + 2 * B * E) / n ^ 2)) (hmX : mX = B * a) (hmZ : mZ = E * (a * pk / sv))
    (hα' : 0 ≤ α') (hα : α' * (1 + 6 * M / n) + 2 * M / (n * w) ≤ α)
    (hβ : β' + α' * (M / n * (w ^ 2 + 31 * M)) + 2 * M / n * (C₁ + 2 * w) ≤ β) :
    -E * log sv + α' * (hsq (y - B) - 2 * max (y - B) 0 * (mU - mX - mZ - (y₁ - y))
        + (2 * ((mU + mX + mZ) ^ 2 + (mU + mX + mZ)) + 2 * (y₁ - y) ^ 2)) + β'
      ≤ α * hsq (y - B) + β := by
  have hn2 : 0 < n ^ 2 := by positivity
  have hM0 : 0 < M := by linarith
  have hM2 : M ≤ M ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hM0.le hM1
  have hM3 : M ^ 2 ≤ M ^ 3 := by
    rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg M) hM1
  have hMn : 100 * M ≤ n := by linarith
  have hM2n : 100 * M ^ 2 ≤ n := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = D + w := ⟨_, rfl⟩
  rw [← hd] at ha hpk
  have hd1 : 1 ≤ d := by linarith
  have hd2M : d ≤ 2 * M := by linarith
  have haDn : a ≤ d / n := by
    rw [ha]; have : 0 ≤ (B + E) ^ 2 / n ^ 2 := by positivity
    linarith
  have ha2 : a ≤ 2 * M / n := haDn.trans (div_le_div_of_nonneg_right hd2M hn.le)
  have hMn' : 2 * M / n ≤ 1 / 50 := by rw [div_le_iff₀ hn]; linarith
  have hpk0 : 0 ≤ pk := hpk ▸ le_min zero_le_one (by positivity)
  have hpk1 : pk ≤ 1 := hpk ▸ min_le_left _ _
  have hpkB : pk ≤ 2 * B / d := hpk ▸ min_le_right _ _
  have hapk0 : 0 ≤ a * pk := mul_nonneg ha0 hpk0
  have hx0 : 0 ≤ a * (1 - pk) := mul_nonneg ha0 (sub_nonneg.2 hpk1)
  have hxe : a * (1 - pk) = a - a * pk := by ring
  have hsv12 : 1 / 2 ≤ sv := by rw [hsv]; linarith
  have hsv' : 1 - sv ≤ 2 * M / n := by rw [hsv]; linarith
  have hsv0 : 0 < sv := by linarith
  -- the means
  have hBE : B ^ 2 + 2 * B * E ≤ M ^ 2 := by
    have h1 : (B + E) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by linarith) hj 2
    have h2 : 0 ≤ E ^ 2 := sq_nonneg E
    linarith [show (B + E) ^ 2 = B ^ 2 + 2 * B * E + E ^ 2 by ring]
  obtain ⟨hR1, hmUle⟩ := arith_mU hn hM0.le hm hm' (by positivity) hBE
  rw [← hmU] at hR1 hmUle
  have hmU0 : 0 ≤ mU := by rw [hmU]; exact mul_nonneg (by linarith) (by positivity)
  have hR2 : mX ≤ B * d / n := by
    rw [hmX, mul_div_assoc]; exact mul_le_mul_of_nonneg_left haDn hB
  have hmXle : mX ≤ 2 * M ^ 2 / n := by
    rw [hmX]
    calc B * a ≤ M * (2 * M / n) := mul_le_mul (by linarith) ha2 ha0 hM0.le
      _ = 2 * M ^ 2 / n := by ring
  have hmX0 : 0 ≤ mX := hmX ▸ mul_nonneg hB ha0
  have hapk : a * pk ≤ 2 * B / n := by
    calc a * pk ≤ d / n * (2 * B / d) := mul_le_mul haDn hpkB hpk0 (by positivity)
      _ = 2 * B / n := by field_simp
  have hmZsv : mZ * sv = E * (a * pk) := by rw [hmZ]; field_simp
  have hmZ0 : 0 ≤ mZ := by rw [hmZ]; exact mul_nonneg hE (div_nonneg (mul_nonneg ha0 hpk0) hsv0.le)
  have hEB : E * B ≤ M ^ 2 := by
    calc E * B ≤ M * M := mul_le_mul (by linarith) (by linarith) hB hM0.le
      _ = M ^ 2 := by ring
  have hsv1 : sv ≤ 1 := by rw [hsv]; linarith
  obtain ⟨hmZle, hR3⟩ := arith_mZ hn hM0.le hsv12 hsv1 hsv' hmZsv hmZ0 hE hapk hEB
  -- the center
  have hyD : |y * (y - D) / n| ≤ M ^ 2 / n := by
    rw [abs_div, abs_of_pos hn]
    apply div_le_div_of_nonneg_right _ hn.le
    rw [abs_mul, abs_of_nonneg hy0]
    have : |y - D| ≤ M := abs_le.2 ⟨by linarith, by linarith⟩
    calc y * |y - D| ≤ M * M := mul_le_mul hyM this (abs_nonneg _) hM0.le
      _ = M ^ 2 := by ring
  obtain ⟨hR4, hδ2⟩ := arith_center hn hM1 hnM hy₁ hyD
  -- the mean change of the gap
  have hR5 : -((y - B) * (y + B - d) + y * w) / n - 14 * M ^ 3 / n ^ 2 ≤ mU - mX - mZ - (y₁ - y) := by
    have e : -((y - B) * (y + B - d) + y * w) / n
        = (B ^ 2 + 2 * B * E) / n - B * d / n - 2 * B * E / n - y * (y - D) / n := by
      rw [hd]; field_simp; ring
    rw [e]
    have e2 : (B ^ 2 + 2 * B * E) / n - B * d / n - 2 * B * E / n - y * (y - D) / n - 14 * M ^ 3 / n ^ 2
        = ((B ^ 2 + 2 * B * E) / n - M ^ 3 / n ^ 2) - B * d / n - (2 * B * E / n + 8 * M ^ 3 / n ^ 2)
          - (y * (y - D) / n + 5 * M ^ 3 / n ^ 2) := by ring
    rw [e2]
    gcongr
  have hR6 := arith_drift (ζ := y - B) (zp := max (y - B) 0) hn hM0.le rfl rfl hy0 hyM (by linarith)
    (by linarith) hR5
  -- the second moment
  have hμ : mU + mX + mZ ≤ 7 * M ^ 2 / n := by
    have : M ^ 2 / n + 2 * M ^ 2 / n + 4 * M ^ 2 / n = 7 * M ^ 2 / n := by ring
    linarith
  have hμ1 : mU + mX + mZ ≤ 1 := hμ.trans (by rw [div_le_one hn]; linarith)
  have hR7 : 2 * ((mU + mX + mZ) ^ 2 + (mU + mX + mZ)) + 2 * (y₁ - y) ^ 2 ≤ 30 * M ^ 2 / n := by
    have h1 : (mU + mX + mZ) ^ 2 ≤ mU + mX + mZ := by
      have h0 : 0 ≤ mU + mX + mZ := by linarith
      calc (mU + mX + mZ) ^ 2 = (mU + mX + mZ) * (mU + mX + mZ) := sq _
        _ ≤ 1 * (mU + mX + mZ) := mul_le_mul_of_nonneg_right hμ1 h0
        _ = _ := one_mul _
    have : 30 * M ^ 2 / n = 4 * (7 * M ^ 2 / n) + 2 * (M ^ 2 / n) := by ring
    linarith
  -- the kill term
  have hR8 := arith_kill (E := E) (a := a) (pk := pk) (d := d) (B := B) (C₁ := C₁) (w := w)
    (zp := max (y - B) 0) (ζ := y - B) (y := y) (D := D) hn hM0.le hE (by linarith) ha0 haDn
    (by linarith) hpk hd hw hDy hy0 rfl rfl hC₁ hB (by linarith)
  rw [← hsv] at hR8
  -- combine
  set zp := max (y - B) 0 with hzp
  have hh : hsq (y - B) = zp ^ 2 := rfl
  have h14 : 14 * M ^ 3 / n ^ 2 ≤ M / n := by
    rw [div_le_div_iff₀ hn2 hn]
    have : 14 * M ^ 3 * n ≤ M * n ^ 2 := by
      have : 14 * M ^ 2 ≤ n := by linarith
      calc 14 * M ^ 3 * n = M * (14 * M ^ 2) * n := by ring
        _ ≤ M * n * n := by gcongr
        _ = M * n ^ 2 := by ring
    linarith
  have hz2 : 0 ≤ zp ^ 2 + 1 := by positivity
  have h14' : 14 * M ^ 3 / n ^ 2 * (zp ^ 2 + 1) ≤ M / n * (zp ^ 2 + 1) := mul_le_mul_of_nonneg_right h14 hz2
  have e1 : (4 * M * zp ^ 2 + M * (zp ^ 2 + w ^ 2)) / n + M / n * (zp ^ 2 + 1) + 30 * M ^ 2 / n
      = 6 * M / n * zp ^ 2 + M / n * (w ^ 2 + 1 + 30 * M) := by field_simp; ring
  have e2 : M / n * (w ^ 2 + 1 + 30 * M) ≤ M / n * (w ^ 2 + 31 * M) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hdrift : zp ^ 2 - 2 * zp * (mU - mX - mZ - (y₁ - y))
      + (2 * ((mU + mX + mZ) ^ 2 + (mU + mX + mZ)) + 2 * (y₁ - y) ^ 2)
      ≤ (1 + 6 * M / n) * zp ^ 2 + M / n * (w ^ 2 + 31 * M) := by
    have : -(2 * zp * (mU - mX - mZ - (y₁ - y))) = -2 * zp * (mU - mX - mZ - (y₁ - y)) := by ring
    linarith
  have hα2 : α' * ((1 + 6 * M / n) * zp ^ 2) + 2 * M / (n * w) * zp ^ 2 ≤ α * zp ^ 2 := by
    have := mul_le_mul_of_nonneg_right hα (sq_nonneg zp)
    linarith [show (α' * (1 + 6 * M / n) + 2 * M / (n * w)) * zp ^ 2
      = α' * ((1 + 6 * M / n) * zp ^ 2) + 2 * M / (n * w) * zp ^ 2 by ring]
  have h3 := mul_le_mul_of_nonneg_left hdrift hα'
  rw [hh]
  have e3 : α' * ((1 + 6 * M / n) * zp ^ 2 + M / n * (w ^ 2 + 31 * M))
      = α' * ((1 + 6 * M / n) * zp ^ 2) + α' * (M / n * (w ^ 2 + 31 * M)) := by ring
  linarith

/-! ### Three independent counts -/

/-- `𝔼 f(V, X, Z)` for three independent counts. -/
noncomputable def B3 (l₂ l₃ l₄ : List ℝ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  bexp l₂ fun v => bexp l₃ fun x => bexp l₄ fun z => f v x z

section B3

variable {l₂ l₃ l₄ : List ℝ}

lemma B3_mono (h₂ : Probs l₂) (h₃ : Probs l₃) (h₄ : Probs l₄) {f g : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ v x z, x ≤ l₃.length → z ≤ l₄.length → f v x z ≤ g v x z) : B3 l₂ l₃ l₄ f ≤ B3 l₂ l₃ l₄ g :=
  bexp_mono h₂ fun v => bexp_mono_supp h₃ fun x hx => bexp_mono_supp h₄ fun z hz => h v x z hx hz

lemma B3_add (f g : ℕ → ℕ → ℕ → ℝ) :
    B3 l₂ l₃ l₄ (fun v x z => f v x z + g v x z) = B3 l₂ l₃ l₄ f + B3 l₂ l₃ l₄ g := by
  unfold B3; simp only [bexp_add]

lemma B3_mul_left (c : ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    B3 l₂ l₃ l₄ (fun v x z => c * f v x z) = c * B3 l₂ l₃ l₄ f := by
  unfold B3; simp only [bexp_mul_left]

lemma B3_const (c : ℝ) : B3 l₂ l₃ l₄ (fun _ _ _ => c) = c := by
  unfold B3; simp only [bexp_const]

lemma B3_sub (f g : ℕ → ℕ → ℕ → ℝ) :
    B3 l₂ l₃ l₄ (fun v x z => f v x z - g v x z) = B3 l₂ l₃ l₄ f - B3 l₂ l₃ l₄ g := by
  have := B3_add (l₂ := l₂) (l₃ := l₃) (l₄ := l₄) f (fun v x z => -1 * g v x z)
  rw [B3_mul_left] at this
  simp only [neg_one_mul, ← sub_eq_add_neg] at this
  rw [this]

lemma B3_jensen (h₂ : Probs l₂) (h₃ : Probs l₃) (h₄ : Probs l₄) (φ : ℕ → ℕ → ℕ → ℝ) :
    exp (B3 l₂ l₃ l₄ φ) ≤ B3 l₂ l₃ l₄ (fun v x z => exp (φ v x z)) := by
  unfold B3
  refine (exp_bexp_le h₂ _).trans (bexp_mono h₂ fun v => ?_)
  refine (exp_bexp_le h₃ _).trans (bexp_mono h₃ fun x => ?_)
  exact exp_bexp_le h₄ _

lemma B3_v : B3 l₂ l₃ l₄ (fun v _ _ => (v : ℝ)) = l₂.sum := by
  unfold B3; simp only [bexp_const, bexp_id]

lemma B3_x : B3 l₂ l₃ l₄ (fun _ x _ => (x : ℝ)) = l₃.sum := by
  unfold B3; simp only [bexp_const, bexp_id]

lemma B3_z : B3 l₂ l₃ l₄ (fun _ _ z => (z : ℝ)) = l₄.sum := by
  unfold B3; simp only [bexp_id, bexp_const]

lemma B3_sq (h₂ : Probs l₂) (h₃ : Probs l₃) (h₄ : Probs l₄) :
    B3 l₂ l₃ l₄ (fun v x z => ((v : ℝ) + x + z) ^ 2) ≤ (l₂.sum + l₃.sum + l₄.sum) ^ 2 + (l₂.sum + l₃.sum + l₄.sum) := by
  have e : B3 l₂ l₃ l₄ (fun v x z => ((v : ℝ) + x + z) ^ 2) = bexp (l₂ ++ (l₃ ++ l₄)) (fun k => (k : ℝ) ^ 2) := by
    rw [bexp_append]; unfold B3
    refine congrArg (bexp l₂) (funext fun v => ?_)
    rw [bexp_append]
    refine congrArg (bexp l₃) (funext fun x => congrArg (bexp l₄) (funext fun z => ?_))
    push_cast; ring
  rw [e]
  have h := bexp_sq_le (probs_append h₂ (probs_append h₃ h₄))
  simp only [List.sum_append] at h
  have e2 : l₂.sum + (l₃.sum + l₄.sum) = l₂.sum + l₃.sum + l₄.sum := by ring
  rw [e2] at h; exact h

lemma B3_pen (h₂ : Probs l₂) (h₃ : Probs l₃) (h₄ : Probs l₄) :
    B3 l₂ l₃ l₄ (fun _ x z => ((x : ℝ) + z) ^ 2 - (x + z)) ≤ (l₃.sum + l₄.sum) ^ 2 := by
  have e : B3 l₂ l₃ l₄ (fun _ x z => ((x : ℝ) + z) ^ 2 - (x + z))
      = bexp (l₃ ++ l₄) (fun k => (k : ℝ) ^ 2 - k) := by
    unfold B3
    rw [show (fun _ : ℕ => bexp l₃ fun x => bexp l₄ fun z => ((x : ℝ) + z) ^ 2 - (x + z))
      = fun _ => bexp (l₃ ++ l₄) (fun k => (k : ℝ) ^ 2 - k) from ?_, bexp_const]
    funext v
    rw [bexp_append]
    refine congrArg (bexp l₃) (funext fun x => congrArg (bexp l₄) (funext fun z => ?_))
    push_cast; ring
  rw [e]
  have h := bexp_sq_sub_le (probs_append h₃ h₄)
  simpa only [List.sum_append] using h

end B3

/-! ### One round of the bulk -/

lemma nat_sq_sub_nonneg (k : ℕ) : 0 ≤ (k : ℝ) ^ 2 - k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; norm_num
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    nlinarith

lemma sq_diff_le {v x z : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) (hz : 0 ≤ z) (δ : ℝ) :
    (v - x - z - δ) ^ 2 ≤ 2 * (v + x + z) ^ 2 + 2 * δ ^ 2 := by
  have h1 : (v - x - z - δ) ^ 2 ≤ 2 * (v - x - z) ^ 2 + 2 * δ ^ 2 := by
    nlinarith [sq_nonneg (v - x - z + δ)]
  have h2 : (v - x - z) ^ 2 ≤ (v + x + z) ^ 2 := by nlinarith [mul_nonneg hv hx, mul_nonneg hv hz]
  linarith

lemma list_sum_rep (m : ℕ) (p : ℝ) : (List.replicate m p).sum = m * p := by
  simp [List.sum_replicate]

variable {n J : ℕ} [NeZero n]

/-- **One round of the bulk, priced by Jensen's inequality.** If the potential decreases in mean
(`key`, the inequality of `bulk_real`), then one round of the split, restricted to the bulk and the kill, keeps
`e^{-ψ}` up to the probability `(ba + ea')²/2` that the bulk would go negative. -/
theorem bulk_round {d : ℝ} {b e : ℕ} (hA : TwoChoices.Admissible n J d) (hd2 : 2 * d ≤ n) (hj : b + e < J)
    {α α' β β' y y₁ : ℝ} (hα' : 0 ≤ α') (hβ' : 0 ≤ β')
    (key : -e * log (sv n d b e) + α' * (hsq (y - b) - 2 * max (y - b) 0 * (((n - J : ℕ) : ℝ) * pB n b e
        - b * lv n d (b + e) - e * lvc n d b e - (y₁ - y))
        + (2 * ((((n - J : ℕ) : ℝ) * pB n b e + b * lv n d (b + e) + e * lvc n d b e) ^ 2
          + (((n - J : ℕ) : ℝ) * pB n b e + b * lv n d (b + e) + e * lvc n d b e)) + 2 * (y₁ - y) ^ 2)) + β'
        ≤ α * hsq (y - b) + β) :
    exp (-(α * hsq (y - b) + β)) - (b * lv n d (b + e) + e * lvc n d b e) ^ 2 / 2
      ≤ sv n d b e ^ e * B3 (List.replicate (n - J) (pB n b e)) (List.replicate b (lv n d (b + e)))
          (List.replicate e (lvc n d b e))
          (fun v x z => if x + z ≤ b + v then exp (-(α' * hsq (y₁ - ((b + v - x - z : ℕ) : ℝ)) + β')) else 0) := by
  obtain ⟨a0, a1⟩ := lv_mem hA hj
  obtain ⟨c0, c1⟩ := lvc_mem hA hd2 hj
  obtain ⟨b0, b1⟩ := pB_mem hA hj
  have hs := sv_pos hA hd2 hj
  have hs1 := sv_le_one hA hj
  set a := lv n d (b + e)
  set a' := lvc n d b e
  set m := n - J
  have hU := probs_replicate b0 b1 m
  have hX := probs_replicate a0 a1 b
  have hZ := probs_replicate c0 c1 e
  set lU := List.replicate m (pB n b e)
  set lX := List.replicate b a
  set lZ := List.replicate e a'
  set ζ := y - (b : ℝ)
  set δ := y₁ - y
  -- the penalty for a negative bulk
  set pen : ℕ → ℕ → ℕ → ℝ := fun _ x z => (((x : ℝ) + z) ^ 2 - (x + z)) / 2 + (if b = 0 then (z : ℝ) else 0)
  set Φ : ℕ → ℕ → ℕ → ℝ := fun v x z =>
    α' * (hsq ζ - 2 * max ζ 0 * ((v : ℝ) - x - z - δ) + (2 * ((v : ℝ) + x + z) ^ 2 + 2 * δ ^ 2)) + β'
  have hpt : ∀ v x z, x ≤ lX.length → z ≤ lZ.length →
      exp (-Φ v x z) - pen v x z
        ≤ if x + z ≤ b + v then exp (-(α' * hsq (y₁ - ((b + v - x - z : ℕ) : ℝ)) + β')) else 0 := by
    intro v x z hx hz
    simp only [lX, lZ, List.length_replicate] at hx hz
    have hpen0 : 0 ≤ pen v x z := by
      simp only [pen]
      have : (0 : ℝ) ≤ ((x : ℝ) + z) ^ 2 - (x + z) := by
        have := nat_sq_sub_nonneg (x + z); push_cast at this; exact this
      have : (0 : ℝ) ≤ if b = 0 then (z : ℝ) else 0 := by split_ifs <;> positivity
      positivity
    split_ifs with hc
    · -- the bulk stays nonnegative
      have hcast : ((b + v - x - z : ℕ) : ℝ) = (b : ℝ) + v - x - z := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]
      have h1 : hsq (y₁ - ((b : ℝ) + v - x - z)) ≤ hsq ζ - 2 * max ζ 0 * ((v : ℝ) - x - z - δ)
          + (2 * ((v : ℝ) + x + z) ^ 2 + 2 * δ ^ 2) := by
        have e1 : y₁ - ((b : ℝ) + v - x - z) = ζ - ((v : ℝ) - x - z - δ) := by simp only [ζ, δ]; ring
        rw [e1]
        refine (hsq_sub_le ζ _).trans ?_
        have : ((v : ℝ) - x - z - δ) ^ 2 ≤ 2 * ((v : ℝ) + x + z) ^ 2 + 2 * δ ^ 2 :=
          sq_diff_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) δ
        linarith
      have h2 : α' * hsq (y₁ - ((b : ℝ) + v - x - z)) + β' ≤ Φ v x z := by
        simp only [Φ]; nlinarith
      have h3 := exp_le_exp.2 (neg_le_neg h2)
      linarith
    · -- the path is killed: the penalty is at least one
      have hΦ : 0 ≤ Φ v x z := by
        have : 0 ≤ α' * hsq (y₁ - ((b : ℝ) + v - x - z)) + β' := by
          have := hsq_nonneg (y₁ - ((b : ℝ) + v - x - z)); positivity
        -- `Φ` is above the true potential, which is nonnegative
        have e1 : y₁ - ((b : ℝ) + v - x - z) = ζ - ((v : ℝ) - x - z - δ) := by simp only [ζ, δ]; ring
        have h1 := hsq_sub_le ζ ((v : ℝ) - x - z - δ)
        have : ((v : ℝ) - x - z - δ) ^ 2 ≤ 2 * ((v : ℝ) + x + z) ^ 2 + 2 * δ ^ 2 :=
          sq_diff_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) δ
        have h0 := hsq_nonneg (ζ - ((v : ℝ) - x - z - δ))
        simp only [Φ]
        have h2 : 0 ≤ hsq ζ - 2 * max ζ 0 * ((v : ℝ) - x - z - δ) + (2 * ((v : ℝ) + x + z) ^ 2 + 2 * δ ^ 2) := by
          linarith only [h0, h1, this]
        exact add_nonneg (mul_nonneg hα' h2) hβ'
      have he : exp (-Φ v x z) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have hp1 : 1 ≤ pen v x z := by
        simp only [pen]
        push_neg at hc
        rcases Nat.eq_zero_or_pos b with hb | hb
        · have hx0 : x = 0 := by omega
          have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
          rw [if_pos hb]
          have : (0 : ℝ) ≤ (((x : ℝ) + z) ^ 2 - (x + z)) / 2 := by
            rw [hx0]; push_cast; nlinarith
          linarith
        · have h2 : (2 : ℝ) ≤ (x : ℝ) + z := by exact_mod_cast (show 2 ≤ x + z by omega)
          rw [if_neg (by omega)]
          nlinarith
      linarith
  -- integrate the pointwise bound
  have hI : B3 lU lX lZ (fun v x z => exp (-Φ v x z)) - B3 lU lX lZ pen
      ≤ B3 lU lX lZ (fun v x z => if x + z ≤ b + v then exp (-(α' * hsq (y₁ - ((b + v - x - z : ℕ) : ℝ))
          + β')) else 0) := by
    rw [← B3_sub]
    exact B3_mono hU hX hZ hpt
  -- the penalty has small mean
  have hpen : B3 lU lX lZ pen ≤ (b * a + e * a') ^ 2 / 2 := by
    have hsplit : B3 lU lX lZ pen = (1 / 2) * B3 lU lX lZ (fun _ x z => ((x : ℝ) + z) ^ 2 - (x + z))
        + (if b = 0 then 1 else 0) * B3 lU lX lZ (fun _ _ z => (z : ℝ)) := by
      rw [← B3_mul_left, ← B3_mul_left, ← B3_add]
      congr 1; funext v x z; simp only [pen]; split_ifs <;> ring
    rw [hsplit, B3_z]
    have h1 := B3_pen hU hX hZ (l₂ := lU)
    simp only [lX, lZ, list_sum_rep] at h1 ⊢
    have h2 : (if b = 0 then (1 : ℝ) else 0) * (e * a') = 0 := by
      split_ifs with hb
      · have : a' = 0 := by
          simp only [a', lvc, keep, hb, Nat.cast_zero, mul_zero, zero_div, min_eq_right zero_le_one]
        rw [this]; ring
      · ring
    rw [h2]; linarith
  -- Jensen
  have hJ : exp (-B3 lU lX lZ Φ) ≤ B3 lU lX lZ (fun v x z => exp (-Φ v x z)) := by
    have := B3_jensen hU hX hZ (fun v x z => -Φ v x z)
    rw [show B3 lU lX lZ (fun v x z => -Φ v x z) = -B3 lU lX lZ Φ by
      rw [show (fun v x z => -Φ v x z) = fun v x z => (-1) * Φ v x z by funext v x z; ring, B3_mul_left]
      ring] at this
    exact this
  -- the mean of the potential
  have hΦmean : B3 lU lX lZ Φ ≤ α' * (hsq ζ - 2 * max ζ 0 * (((m : ℕ) : ℝ) * pB n b e - b * a - e * a' - δ)
      + (2 * ((((m : ℕ) : ℝ) * pB n b e + b * a + e * a') ^ 2 + (((m : ℕ) : ℝ) * pB n b e + b * a + e * a'))
        + 2 * δ ^ 2)) + β' := by
    have hform : Φ = fun (v x z : ℕ) => (α' * (hsq ζ + 2 * max ζ 0 * δ + 2 * δ ^ 2) + β')
        + (-2 * α' * max ζ 0) * (v : ℝ) + (2 * α' * max ζ 0) * (x : ℝ) + (2 * α' * max ζ 0) * (z : ℝ)
        + (2 * α') * ((v : ℝ) + x + z) ^ 2 := by
      funext v x z; simp only [Φ]; ring
    rw [hform, B3_add, B3_add, B3_add, B3_add, B3_const, B3_mul_left, B3_mul_left, B3_mul_left, B3_mul_left,
      B3_v, B3_x, B3_z]
    have hsq' := B3_sq hU hX hZ
    simp only [lU, lX, lZ, list_sum_rep] at hsq' ⊢
    have hα2 : 0 ≤ 2 * α' := by linarith
    have := mul_le_mul_of_nonneg_left hsq' hα2
    linarith only [this]
  -- assemble
  have hexp : sv n d b e ^ e * exp (-B3 lU lX lZ Φ) ≥ exp (-(α * hsq ζ + β)) := by
    rw [← exp_log hs, ← exp_nat_mul, ← exp_add]
    apply exp_le_exp.2
    have : -(e : ℝ) * log (sv n d b e) + B3 lU lX lZ Φ ≤ α * hsq ζ + β := by
      linarith only [key, hΦmean]
    linarith only [this]
  have hsv0 : 0 ≤ sv n d b e ^ e := by positivity
  have hsv1 : sv n d b e ^ e ≤ 1 := pow_le_one₀ hs.le hs1
  have hP0 : 0 ≤ B3 lU lX lZ pen := by
    have := B3_mono hU hX hZ (f := fun _ _ _ => (0 : ℝ)) (g := pen) fun v x z hx hz => by
      simp only [pen]
      have : (0 : ℝ) ≤ ((x : ℝ) + z) ^ 2 - (x + z) := by
        have := nat_sq_sub_nonneg (x + z); push_cast at this; exact this
      have : (0 : ℝ) ≤ if b = 0 then (z : ℝ) else 0 := by split_ifs <;> positivity
      positivity
    rwa [B3_const] at this
  calc exp (-(α * hsq ζ + β)) - (b * a + e * a') ^ 2 / 2
      ≤ sv n d b e ^ e * exp (-B3 lU lX lZ Φ) - B3 lU lX lZ pen := by linarith only [hexp, hpen]
    _ ≤ sv n d b e ^ e * (B3 lU lX lZ (fun v x z => exp (-Φ v x z)) - B3 lU lX lZ pen) := by
        have h1 := mul_le_mul_of_nonneg_left hJ hsv0
        have h2 : sv n d b e ^ e * B3 lU lX lZ pen ≤ B3 lU lX lZ pen := by
          calc _ ≤ 1 * B3 lU lX lZ pen := mul_le_mul_of_nonneg_right hsv1 hP0
            _ = _ := one_mul _
        rw [mul_sub]
        linarith only [h1, h2]
    _ ≤ _ := mul_le_mul_of_nonneg_left hI hsv0

end ReportFacts.Tilt

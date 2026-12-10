import ReportFacts.TiltExplicit

/-!
# Lemma `lem:tilt`: the asymptotic estimates

Bounds on the Jensen price `α₀ + H·Bc` of the bulk and the eventual inequalities used in `tilt`.
-/

open Real Filter

namespace ReportFacts.Tilt

/-- For every `A`, `k` and `s > 0`, eventually `A·(log n)^k ≤ n^s`. -/
lemma ev_log_pow (A : ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, A * log n ^ k ≤ (n : ℝ) ^ s := by
  rcases le_or_gt A 0 with hA | hA
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : 0 ≤ log n := log_nonneg h1
    exact (mul_nonpos_of_nonpos_of_nonneg hA (by positivity)).trans (by positivity)
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).bound (c := 1 / A) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with n hn hn1
  have hl : 0 ≤ log (n : ℝ) := log_nonneg hn1
  rw [rpow_natCast, norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)] at hn
  rw [← le_div_iff₀' hA]
  calc log (n : ℝ) ^ k ≤ 1 / A * (n : ℝ) ^ s := hn
    _ = (n : ℝ) ^ s / A := by ring

/-- For every `B`, eventually `B ≤ log n`. -/
lemma ev_le_log (B : ℝ) : ∀ᶠ n : ℕ in atTop, B ≤ log n :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop B)

/-- `H·M/n ≤ U(K+1)` when `H ≤ U·n/ℓ` and `M ≤ (K+1)ℓ`. -/
lemma HM_bound {n M U K ℓ : ℝ} {H : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) (hM : 0 ≤ M) (hU : 0 ≤ U)
    (hH : (H : ℝ) ≤ U * n / ℓ) (hMℓ : M ≤ (K + 1) * ℓ) : (H : ℝ) * M / n ≤ U * (K + 1) := by
  have h1 : (H : ℝ) * M / n ≤ U * n / ℓ * M / n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hH hM) hn.le
  have h2 : U * n / ℓ * M / n = U * (M / ℓ) := by field_simp
  have h3 : M / ℓ ≤ K + 1 := by rw [div_le_iff₀ hℓ]; exact hMℓ
  have h4 : U * (M / ℓ) ≤ U * (K + 1) := mul_le_mul_of_nonneg_left h3 hU
  linarith

/-- `α₀ ≤ e^{12U(K+1)}/w` when `H ≤ U·n/ℓ` and `M ≤ (K+1)ℓ`. -/
lemma alpha_bound {n M w U K ℓ : ℝ} {H : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) (hM : 0 ≤ M) (hw : 1 ≤ w)
    (hU : 0 ≤ U) (hH : (H : ℝ) ≤ U * n / ℓ) (hMℓ : M ≤ (K + 1) * ℓ) :
    alpha n M w H 0 ≤ exp (12 * U * (K + 1)) / w := by
  unfold alpha
  rw [Nat.sub_zero]
  have hx : 0 ≤ 2 * (6 * M / n) := by positivity
  have h1 : (1 + 2 * (6 * M / n)) ^ H ≤ exp (H * (2 * (6 * M / n))) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (2 * (6 * M / n))]) H
  have h2 : (H : ℝ) * (2 * (6 * M / n)) ≤ 12 * U * (K + 1) := by
    have := HM_bound hn hℓ hM hU hH hMℓ
    have e : (H : ℝ) * (2 * (6 * M / n)) = 12 * ((H : ℝ) * M / n) := by ring
    rw [e]; linarith
  have h3 := exp_le_exp.mpr h2
  have hw0 : 0 < w := by linarith
  have h4 : (1 + 2 * (6 * M / n)) ^ H ≤ exp (12 * U * (K + 1)) := h1.trans h3
  have h5 : 1 / (3 * w) ≤ 1 / w := one_div_le_one_div_of_le hw0 (by linarith)
  calc 1 / (3 * w) * (1 + 2 * (6 * M / n)) ^ H ≤ 1 / w * exp (12 * U * (K + 1)) :=
        mul_le_mul h5 h4 (by positivity) (by positivity)
    _ = exp (12 * U * (K + 1)) / w := by ring

/-- **The Jensen price of the bulk is `O(w)`.** With `A = e^{12U(K+1)}`,
`α₀ + H·Bc ≤ A + U(K+1)(A(1 + 31(K+1)) + 2(C₁ + 2))·w` when `H ≤ U·n/ℓ`, `M ≤ (K+1)ℓ` and `ℓ ≤ w²`. -/
lemma price_bound {n M w U K ℓ C₁ : ℝ} {H : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ) (hM : 0 ≤ M) (hw : 1 ≤ w)
    (hU : 0 ≤ U) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁) (hH : (H : ℝ) ≤ U * n / ℓ) (hMℓ : M ≤ (K + 1) * ℓ)
    (hℓw : ℓ ≤ w ^ 2) :
    alpha n M w H 0 + H * Bc n M w C₁ H
      ≤ exp (12 * U * (K + 1))
        + U * (K + 1) * (exp (12 * U * (K + 1)) * (1 + 31 * (K + 1)) + 2 * (C₁ + 2)) * w := by
  set A := exp (12 * U * (K + 1)) with hA
  have hA0 : 0 < A := exp_pos _
  have hw0 : 0 < w := by linarith
  have hα := alpha_bound hn hℓ hM hw hU hH hMℓ
  rw [← hA] at hα
  have hα0 : 0 ≤ alpha n M w H 0 := by unfold alpha; positivity
  have hP := HM_bound hn hℓ hM hU hH hMℓ
  have hP0 : 0 ≤ (H : ℝ) * M / n := by positivity
  have hMw : M ≤ (K + 1) * w ^ 2 := hMℓ.trans (mul_le_mul_of_nonneg_left hℓw (by linarith))
  -- the two parts of `H·Bc`
  have e : (H : ℝ) * Bc n M w C₁ H = alpha n M w H 0 * ((H : ℝ) * M / n) * (w ^ 2 + 31 * M)
      + 2 * ((H : ℝ) * M / n) * (C₁ + 2 * w) := by unfold Bc; ring
  have hsq : w ^ 2 + 31 * M ≤ (1 + 31 * (K + 1)) * w ^ 2 := by linarith
  have t1 : alpha n M w H 0 * ((H : ℝ) * M / n) * (w ^ 2 + 31 * M)
      ≤ A / w * (U * (K + 1)) * ((1 + 31 * (K + 1)) * w ^ 2) :=
    mul_le_mul (mul_le_mul hα hP hP0 (by positivity)) hsq (by positivity) (by positivity)
  have t1' : A / w * (U * (K + 1)) * ((1 + 31 * (K + 1)) * w ^ 2)
      = U * (K + 1) * (A * (1 + 31 * (K + 1))) * w := by field_simp
  have t2 : 2 * ((H : ℝ) * M / n) * (C₁ + 2 * w) ≤ 2 * (U * (K + 1)) * ((C₁ + 2) * w) := by
    have : C₁ + 2 * w ≤ (C₁ + 2) * w := by nlinarith
    exact mul_le_mul (by linarith) this (by positivity) (by positivity)
  have t3 : alpha n M w H 0 ≤ A := hα.trans (div_le_self hA0.le hw)
  rw [e]
  have t4 : U * (K + 1) * (A * (1 + 31 * (K + 1)) + 2 * (C₁ + 2)) * w
      = U * (K + 1) * (A * (1 + 31 * (K + 1))) * w + 2 * (U * (K + 1)) * ((C₁ + 2) * w) := by ring
  linarith

/-- **The excess has enough time.** If `J ≤ n/100`, `J ≤ Kℓ`, `H > U·n/ℓ - 1` and
`((2c+1)K + 1)ℓ² ≤ (U - c)n`, then `n²/(n-J)·c/ℓ + (J - 1) ≤ H`. -/
lemma time_bound {n J ℓ c U K : ℝ} {H : ℕ} (hn : 0 < n) (hℓ : 1 ≤ ℓ) (hc : 0 < c) (hJ0 : 0 ≤ J)
    (hJn : 100 * J ≤ n) (hJK : J ≤ K * ℓ) (hK : 0 ≤ K) (hH : U * n / ℓ < H + 1)
    (hev : ((2 * c + 1) * K + 1) * ℓ ^ 2 ≤ (U - c) * n) :
    n ^ 2 / (n - J) * (c / ℓ) + (J - 1) ≤ H := by
  have hℓ0 : 0 < ℓ := by linarith
  have hnJ : 0 < n - J := by linarith
  have h1 : n ^ 2 / (n - J) ≤ n + 2 * J := by
    rw [div_le_iff₀ hnJ]; nlinarith
  have h2 : n ^ 2 / (n - J) * (c / ℓ) ≤ (n + 2 * J) * (c / ℓ) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : 2 * J * (c / ℓ) ≤ 2 * c * K * ℓ := by
    have : c / ℓ ≤ c := div_le_self hc.le hℓ
    have : 2 * J * (c / ℓ) ≤ 2 * J * c := mul_le_mul_of_nonneg_left this (by linarith)
    nlinarith
  have h4 : (2 * c + 1) * K * ℓ + 1 ≤ (U - c) * n / ℓ := by
    rw [le_div_iff₀ hℓ0]
    nlinarith
  have h5 : (n + 2 * J) * (c / ℓ) = c * n / ℓ + 2 * J * (c / ℓ) := by ring
  have h6 : (U - c) * n / ℓ = U * n / ℓ - c * n / ℓ := by ring
  linarith

/-- The final comparison of powers of `N`. -/
lemma combine {N κ δ ρ A X Y Z V R : ℝ} (hN : 1 ≤ N) (hδ : 0 < δ) (hκρ : κ + 3 * δ ≤ ρ)
    (hκ1 : κ + 4 * δ ≤ 1) (hX : exp (-A) * N ^ (-δ) ≤ X) (hY : N ^ (-κ - δ) ≤ Y) (hZ : Z ≤ V / N)
    (hV : V ≤ N ^ δ) (hA : 2 * exp A ≤ N ^ δ) (h : X * Y - Z ≤ R) : N ^ (-ρ) ≤ R := by
  have hN0 : 0 < N := by linarith
  set P := N ^ (-κ - 3 * δ) with hP
  have hP0 : 0 ≤ P := by positivity
  have e1 : N ^ (-δ) * N ^ (-κ - δ) = N ^ δ * P := by
    rw [hP, ← rpow_add hN0, ← rpow_add hN0]; ring_nf
  have hXY : exp (-A) * N ^ (-δ) * N ^ (-κ - δ) ≤ X * Y :=
    mul_le_mul hX hY (by positivity) ((by positivity : (0 : ℝ) ≤ exp (-A) * N ^ (-δ)).trans hX)
  have h2 : 2 * P ≤ exp (-A) * N ^ (-δ) * N ^ (-κ - δ) := by
    rw [mul_assoc, e1]
    have : exp (-A) * (2 * exp A) = 2 := by rw [exp_neg]; field_simp
    calc 2 * P = exp (-A) * (2 * exp A) * P := by rw [this]
      _ ≤ exp (-A) * (N ^ δ * P) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hP0) (exp_pos _).le
  have h3 : N ^ (-ρ) ≤ P := rpow_le_rpow_of_exponent_le hN (by linarith)
  have h4 : Z ≤ P := by
    have : V / N ≤ N ^ δ / N := div_le_div_of_nonneg_right hV hN0.le
    have e2 : N ^ δ / N = N ^ (δ - 1) := (rpow_sub_one hN0.ne' δ).symm
    have : N ^ (δ - 1) ≤ P := rpow_le_rpow_of_exponent_le hN (by linarith)
    linarith
  linarith

end ReportFacts.Tilt

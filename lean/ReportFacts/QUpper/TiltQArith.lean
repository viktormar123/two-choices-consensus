import ReportFacts.TiltBulk

/-!
# Lemma `lem:tilt` at power `q`: the arithmetic of one bulk round

This is the arithmetic part of `TiltBulk.lean` (`bulk_real`) at power `q`. Write `N = n^{q-1}` and `P = M^{q-1}`.
With `ζ = y - B` the gap of the bulk below the center and `h(ζ) = ζ₊²`, one round satisfies

* the bulk drift is at least `B(B^{q-1} - d)/N` up to `O(M²P/(nN) + qMP²/N²)`: the gains have mean
  `((B+E)^q - E^q)/N ≥ (B^q + qB^{q-1}E)/N` (`binom_q`), and the charged excess losses have mean at most
  `qB^{q-1}E/N`;
* so `𝔼 h(ζ') ≤ (1 + (2q+2)P/N)·h(ζ) + (M²w²/P + 16qMP)/N`, using `ζ₊(y^q - B^q) ≤ qPζ₊²` and
  `2ζ₊Bw ≤ Pζ₊² + M²w²/P`;
* the kill term is `-E·log(1 - a(1-π)) ≤ (2M(C₁ + w) + (q-1)Ps)/N + (q-1)P/(sN)·ζ₊²` for any `s > 0`, from
  `(d - qB^{q-1})₊ ≤ C₁ + w + (q-1)M^{q-2}ζ₊` (`killgap_q`) and `2ζ₊ ≤ ζ₊²/s + s`.

`bulk_realQ` combines these into the inequality that `bulk_roundQ` (`TiltQBulk.lean`) needs.
-/

open Real

namespace ReportFacts.TiltQ

open ReportFacts.Tilt (hsq hsq_nonneg)

/-- `(B+E)^q - E^q ≥ B^q + q·B^{q-1}·E` for `B, E ≥ 0` and `q ≥ 2`. -/
lemma binom_q {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) {q : ℕ} (hq : 2 ≤ q) :
    B ^ q + q * B ^ (q - 1) * E ≤ (B + E) ^ q - E ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num; nlinarith
  | succ k hk ih =>
    have e1 : k + 1 - 1 = k - 1 + 1 := by omega
    rw [e1, pow_succ (B + E), pow_succ B, pow_succ B, pow_succ E]
    have hBk : B ^ k = B ^ (k - 1) * B := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h0 : 0 ≤ B ^ (k - 1) := pow_nonneg hB _
    have h1 : 0 ≤ E ^ k := pow_nonneg hE _
    have h2 : 0 ≤ B ^ k * E := mul_nonneg (pow_nonneg hB _) hE
    have h3 : 0 ≤ (k : ℝ) * B ^ (k - 1) * E * E := by positivity
    push_cast
    rw [hBk] at ih h2 ⊢
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ B + E), mul_nonneg h1 hB]

/-- `y^k - B^k ≤ k·y^{k-1}·(y - B)` for `0 ≤ B ≤ y`. -/
lemma pow_gap {B y : ℝ} (hB : 0 ≤ B) (hBy : B ≤ y) (k : ℕ) :
    y ^ k - B ^ k ≤ k * y ^ (k - 1) * (y - B) := by
  have h := abs_pow_sub_pow_le (a := y) (b := B) (n := k)
  have hy : 0 ≤ y := hB.trans hBy
  rw [abs_of_nonneg hy, abs_of_nonneg hB, max_eq_left hBy, abs_of_nonneg (by linarith : 0 ≤ y - B)] at h
  calc y ^ k - B ^ k ≤ |y ^ k - B ^ k| := le_abs_self _
    _ ≤ (y - B) * k * y ^ (k - 1) := h
    _ = _ := by ring

/-- `y^{q-1} - q·B^{q-1} ≤ (q-1)·M^{q-2}·(y - B)₊` for `0 ≤ B`, `0 ≤ y ≤ M` and `q ≥ 2`. -/
lemma killgap_q {B y M : ℝ} (hB : 0 ≤ B) (hy : 0 ≤ y) (hyM : y ≤ M) {q : ℕ} (hq : 2 ≤ q) :
    y ^ (q - 1) - q * B ^ (q - 1) ≤ ((q : ℝ) - 1) * M ^ (q - 2) * max (y - B) 0 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hBq : B ^ (q - 1) ≤ q * B ^ (q - 1) := le_mul_of_one_le_left (pow_nonneg hB _) hq1
  have hR : 0 ≤ ((q : ℝ) - 1) * M ^ (q - 2) * max (y - B) 0 :=
    mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (hy.trans hyM) _)) (le_max_right _ _)
  rcases le_total y B with h | h
  · have : y ^ (q - 1) ≤ B ^ (q - 1) := pow_le_pow_left₀ hy h _
    linarith
  · have hg := pow_gap hB h (q - 1)
    rw [max_eq_left (by linarith : 0 ≤ y - B)]
    have e : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [e, show q - 1 - 1 = q - 2 by omega] at hg
    have : ((q : ℝ) - 1) * y ^ (q - 2) * (y - B) ≤ ((q : ℝ) - 1) * M ^ (q - 2) * (y - B) := by
      have := pow_le_pow_left₀ hy hyM (q - 2)
      have h0 : 0 ≤ (q : ℝ) - 1 := by linarith
      have h1 : 0 ≤ y - B := by linarith
      gcongr
    linarith

/-- `ζ₊·(y^q - B^q) ≤ q·M^{q-1}·ζ₊²` with `ζ = y - B`, for `0 ≤ B` and `0 ≤ y ≤ M`. -/
lemma drift_pow {B y M : ℝ} (hB : 0 ≤ B) (hy : 0 ≤ y) (hyM : y ≤ M) (q : ℕ) :
    max (y - B) 0 * (y ^ q - B ^ q) ≤ q * M ^ (q - 1) * max (y - B) 0 ^ 2 := by
  rcases le_total y B with h | h
  · rw [max_eq_right (by linarith : y - B ≤ 0)]; simp
  · rw [max_eq_left (by linarith : 0 ≤ y - B)]
    have hg := pow_gap hB h q
    have hyq : y ^ (q - 1) ≤ M ^ (q - 1) := pow_le_pow_left₀ hy hyM _
    have h1 : 0 ≤ y - B := by linarith
    have : (q : ℝ) * y ^ (q - 1) * (y - B) ≤ q * M ^ (q - 1) * (y - B) := by gcongr
    have := mul_le_mul_of_nonneg_left (hg.trans this) h1
    nlinarith

section arith

variable {q : ℕ} {n N M : ℝ}

set_option maxHeartbeats 1000000 in
/-- The means of one round. `X = (B+E)^q - E^q`, `a` the leave probability, `pk` the charge probability. -/
lemma arithQ_means {B E D w m a pk sv mU mX mZ : ℝ} (hq : 2 ≤ q) (hn : 0 < n) (hN : 0 < N)
    (hM1 : 1 ≤ M) (hB : 0 ≤ B) (hE : 0 ≤ E) (hj : B + E ≤ M) (hD0 : 0 ≤ D) (hw : 0 < w)
    (hd2 : D + w ≤ 2 * M ^ (q - 1)) (hMn : M ≤ n) (hm : n - M ≤ m) (hm' : m ≤ n) (hnM : 12 * q * M ^ q ≤ N)
    (ha : a = (D + w) / N - (B + E) ^ q / (N * n)) (ha0 : 0 ≤ a)
    (hpk : pk = min 1 (q * B ^ (q - 1) / (D + w))) (hsv : sv = 1 - a * (1 - pk))
    (hmU : mU = m * (((B + E) ^ q - E ^ q) / (N * n))) (hmX : mX = B * a) (hmZ : mZ = E * (a * pk / sv)) :
    (B ^ q + q * B ^ (q - 1) * E) / N - M ^ 2 * M ^ (q - 1) / (n * N) ≤ mU ∧ mU ≤ M * M ^ (q - 1) / N ∧ 0 ≤ mU
    ∧ mX ≤ B * (D + w) / N ∧ mX ≤ 2 * M * M ^ (q - 1) / N ∧ 0 ≤ mX
    ∧ mZ ≤ q * B ^ (q - 1) * E / N + 4 * q * M * M ^ (q - 1) * M ^ (q - 1) / N ^ 2
    ∧ mZ ≤ 2 * q * M * M ^ (q - 1) / N ∧ 0 ≤ mZ
    ∧ 1 / 2 ≤ sv ∧ sv ≤ 1 ∧ a * (1 - pk) ≤ 1 / 2 ∧ 0 ≤ a * (1 - pk) ∧ a ≤ 2 * M ^ (q - 1) / N := by
  set P := M ^ (q - 1) with hP
  have hq1 : 1 ≤ q := by omega
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hM0 : 0 < M := by linarith
  have hP1 : 1 ≤ P := one_le_pow₀ hM1
  have hMq : M ^ q = M * P := by rw [hP, ← pow_succ', Nat.sub_add_cancel hq1]
  have hMP : P ≤ M * P := le_mul_of_one_le_left (by linarith) hM1
  have hnMP : 12 * q * (M * P) ≤ N := by rw [← hMq]; exact hnM
  have hPN : 24 * P ≤ N := by nlinarith
  have hMPN : 24 * (M * P) ≤ N := by nlinarith
  have hd0 : 0 < D + w := by linarith
  -- the leave probability
  have haDN : a ≤ (D + w) / N := by
    rw [ha]; have : 0 ≤ (B + E) ^ q / (N * n) := by have := pow_nonneg (by linarith : 0 ≤ B + E) q; positivity
    linarith
  have ha2 : a ≤ 2 * P / N := haDN.trans (div_le_div_of_nonneg_right hd2 hN.le)
  have ha12 : 2 * P / N ≤ 1 / 12 := by rw [div_le_iff₀ hN]; linarith
  have hpk0 : 0 ≤ pk := hpk ▸ le_min zero_le_one (by positivity)
  have hpk1 : pk ≤ 1 := hpk ▸ min_le_left _ _
  have hpkB : pk ≤ q * B ^ (q - 1) / (D + w) := hpk ▸ min_le_right _ _
  have hx0 : 0 ≤ a * (1 - pk) := mul_nonneg ha0 (by linarith)
  have hx1 : a * (1 - pk) ≤ a := by nlinarith
  have hsv12 : 1 / 2 ≤ sv := by rw [hsv]; linarith
  have hsv1 : sv ≤ 1 := by rw [hsv]; linarith
  have hsv' : 1 - sv ≤ 2 * P / N := by rw [hsv]; linarith
  have hsv0 : 0 < sv := by linarith
  -- the gains
  have hBEq : (B + E) ^ q ≤ M * P := hMq ▸ pow_le_pow_left₀ (by linarith) hj q
  have hEq : E ^ q ≤ (B + E) ^ q := pow_le_pow_left₀ hE (by linarith) q
  have hX0 : 0 ≤ (B + E) ^ q - E ^ q := by linarith
  have hXle : (B + E) ^ q - E ^ q ≤ M * P := by linarith [pow_nonneg hE q]
  have hbin := binom_q hB hE hq
  have hm0 : 0 ≤ m := by linarith
  have hU1 : (n - M) * (((B + E) ^ q - E ^ q) / (N * n)) ≤ mU :=
    hmU ▸ mul_le_mul_of_nonneg_right hm (by positivity)
  have eU : (n - M) * (((B + E) ^ q - E ^ q) / (N * n))
      = ((B + E) ^ q - E ^ q) / N - M * ((B + E) ^ q - E ^ q) / (n * N) := by field_simp
  have hU2 : M * ((B + E) ^ q - E ^ q) / (n * N) ≤ M ^ 2 * P / (n * N) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc M * ((B + E) ^ q - E ^ q) ≤ M * (M * P) := mul_le_mul_of_nonneg_left hXle hM0.le
      _ = M ^ 2 * P := by ring
  have hU3 : (B ^ q + q * B ^ (q - 1) * E) / N ≤ ((B + E) ^ q - E ^ q) / N :=
    div_le_div_of_nonneg_right hbin hN.le
  have hUhi : mU ≤ M * P / N := by
    calc mU ≤ n * (((B + E) ^ q - E ^ q) / (N * n)) := hmU ▸ mul_le_mul_of_nonneg_right hm' (by positivity)
      _ = ((B + E) ^ q - E ^ q) / N := by field_simp
      _ ≤ M * P / N := div_le_div_of_nonneg_right hXle hN.le
  have hU0 : 0 ≤ mU := hmU ▸ mul_nonneg hm0 (by positivity)
  -- the bulk losses
  have hXhi : mX ≤ B * (D + w) / N := by rw [hmX, mul_div_assoc]; exact mul_le_mul_of_nonneg_left haDN hB
  have hXhi2 : mX ≤ 2 * M * P / N := by
    rw [hmX]
    calc B * a ≤ M * (2 * P / N) := mul_le_mul (by linarith) ha2 ha0 hM0.le
      _ = 2 * M * P / N := by ring
  have hX0' : 0 ≤ mX := hmX ▸ mul_nonneg hB ha0
  -- the charged excess losses
  have hBP : B ^ (q - 1) ≤ P := pow_le_pow_left₀ hB (by linarith) _
  have hapk : a * pk ≤ q * B ^ (q - 1) / N := by
    calc a * pk ≤ (D + w) / N * (q * B ^ (q - 1) / (D + w)) := mul_le_mul haDN hpkB hpk0 (by positivity)
      _ = q * B ^ (q - 1) / N := by field_simp
  have hmZsv : mZ * sv = E * (a * pk) := by rw [hmZ]; field_simp
  have hZ0 : 0 ≤ mZ := by rw [hmZ]; exact mul_nonneg hE (div_nonneg (mul_nonneg ha0 hpk0) hsv0.le)
  have hZ1 : mZ * sv ≤ q * B ^ (q - 1) * E / N := by
    rw [hmZsv]
    calc E * (a * pk) ≤ E * (q * B ^ (q - 1) / N) := mul_le_mul_of_nonneg_left hapk hE
      _ = q * B ^ (q - 1) * E / N := by ring
  have hZ2 : q * B ^ (q - 1) * E / N ≤ q * M * P / N := by
    apply div_le_div_of_nonneg_right _ hN.le
    have : B ^ (q - 1) * E ≤ P * M := mul_le_mul hBP (by linarith) hE (by linarith)
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    linarith [show (q : ℝ) * B ^ (q - 1) * E = q * (B ^ (q - 1) * E) by ring,
      show (q : ℝ) * M * P = q * (P * M) by ring]
  have hZhi2 : mZ ≤ 2 * q * M * P / N := by
    have : mZ * (1 / 2) ≤ mZ * sv := mul_le_mul_of_nonneg_left hsv12 hZ0
    have e : 2 * q * M * P / N = 2 * (q * M * P / N) := by ring
    linarith
  have hZhi : mZ ≤ q * B ^ (q - 1) * E / N + 4 * q * M * P * P / N ^ 2 := by
    have h5 : mZ * (1 - sv) ≤ 2 * q * M * P / N * (2 * P / N) :=
      mul_le_mul hZhi2 hsv' (by linarith) (by positivity)
    have e : 2 * q * M * P / N * (2 * P / N) = 4 * q * M * P * P / N ^ 2 := by field_simp; ring
    have : mZ = mZ * sv + mZ * (1 - sv) := by ring
    linarith
  exact ⟨by linarith, hUhi, hU0, hXhi, hXhi2, hX0', hZhi, hZhi2, hZ0, hsv12, hsv1, by linarith, hx0,
    ha2⟩

/-- The kill term: `-E·log(1 - a(1-π)) ≤ (2M(C₁ + w) + (q-1)Ps)/N + (q-1)P/(sN)·ζ₊²`. -/
lemma arithQ_kill {E a pk B C₁ w y D s : ℝ} (hq : 2 ≤ q) (hN : 0 < N) (hM1 : 1 ≤ M) (hE : 0 ≤ E)
    (hEM : E ≤ M) (ha0 : 0 ≤ a) (haDn : a ≤ (D + w) / N) (hx1 : a * (1 - pk) ≤ 1 / 2)
    (hpk : pk = min 1 (q * B ^ (q - 1) / (D + w))) (hw : 0 < w) (hD0 : 0 ≤ D)
    (hDy : D ≤ y ^ (q - 1) + C₁) (hy0 : 0 ≤ y) (hyM : y ≤ M) (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B) (hs : 0 < s) :
    -E * log (1 - a * (1 - pk)) ≤ (2 * M * (C₁ + w) + ((q : ℝ) - 1) * M ^ (q - 1) * s) / N
      + ((q : ℝ) - 1) * M ^ (q - 1) / (s * N) * max (y - B) 0 ^ 2 := by
  set zp := max (y - B) 0 with hzp
  have hzp0 : 0 ≤ zp := le_max_right _ _
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hM0 : 0 < M := by linarith
  have hd1 : 0 < D + w := by linarith
  have hpk0 : 0 ≤ pk := hpk ▸ le_min zero_le_one (by positivity)
  have hpk1 : pk ≤ 1 := hpk ▸ min_le_left _ _
  have hx0 : 0 ≤ a * (1 - pk) := mul_nonneg ha0 (by linarith)
  have hsv0 : 0 < 1 - a * (1 - pk) := by linarith
  have hlog : -log (1 - a * (1 - pk)) ≤ 2 * (a * (1 - pk)) := by
    have := one_sub_inv_le_log_of_pos hsv0
    have hinv : (1 - a * (1 - pk))⁻¹ ≤ 1 + 2 * (a * (1 - pk)) := by
      rw [inv_le_iff_one_le_mul₀ hsv0]; nlinarith
    linarith
  set R := M ^ (q - 2) with hR
  have hRM : M * R = M ^ (q - 1) := by
    rw [hR, ← pow_succ', show q - 2 + 1 = q - 1 by omega]
  have hR0 : 0 ≤ R := pow_nonneg hM0.le _
  have hdpk : (D + w) * (1 - pk) ≤ max (D + w - q * B ^ (q - 1)) 0 := by
    rcases le_total 1 (q * B ^ (q - 1) / (D + w)) with h1 | h1
    · have : pk = 1 := hpk ▸ min_eq_left h1
      rw [this]; simp
    · have : pk = q * B ^ (q - 1) / (D + w) := hpk ▸ min_eq_right h1
      rw [this, mul_sub, mul_one, mul_div_cancel₀ _ hd1.ne']
      exact le_max_left _ _
  have hgap := killgap_q hB hy0 hyM hq
  rw [← hzp, ← hR] at hgap
  have hmax : max (D + w - q * B ^ (q - 1)) 0 ≤ C₁ + w + ((q : ℝ) - 1) * R * zp := by
    have : 0 ≤ ((q : ℝ) - 1) * R * zp := mul_nonneg (mul_nonneg (by linarith) hR0) hzp0
    apply max_le <;> linarith
  have hx : a * (1 - pk) ≤ (C₁ + w + ((q : ℝ) - 1) * R * zp) / N := by
    calc a * (1 - pk) ≤ (D + w) / N * (1 - pk) := mul_le_mul_of_nonneg_right haDn (by linarith)
      _ = (D + w) * (1 - pk) / N := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (hdpk.trans hmax) hN.le
  have hE2 : -E * log (1 - a * (1 - pk)) ≤ M * (2 * ((C₁ + w + ((q : ℝ) - 1) * R * zp) / N)) := by
    have h1 : -log (1 - a * (1 - pk)) ≤ 2 * ((C₁ + w + ((q : ℝ) - 1) * R * zp) / N) := by linarith
    have h2 : 0 ≤ 2 * ((C₁ + w + ((q : ℝ) - 1) * R * zp) / N) := by
      have : 0 ≤ ((q : ℝ) - 1) * R * zp := mul_nonneg (mul_nonneg (by linarith) hR0) hzp0
      positivity
    have := mul_le_mul_of_nonneg_left h1 hE
    have := mul_le_mul_of_nonneg_right hEM h2
    linarith [show -E * log (1 - a * (1 - pk)) = E * -log (1 - a * (1 - pk)) by ring]
  have h2zp : 2 * zp ≤ zp ^ 2 / s + s := by
    rw [div_add' _ _ _ hs.ne', le_div_iff₀ hs]
    nlinarith [sq_nonneg (zp - s)]
  have hqR : 0 ≤ ((q : ℝ) - 1) * (M * R) := mul_nonneg (by linarith) (mul_nonneg hM0.le hR0)
  have hmono := mul_le_mul_of_nonneg_left h2zp hqR
  have e : (2 * M * (C₁ + w) + ((q : ℝ) - 1) * M ^ (q - 1) * s) / N
      + ((q : ℝ) - 1) * M ^ (q - 1) / (s * N) * zp ^ 2
      = (2 * M * (C₁ + w) + ((q : ℝ) - 1) * (M * R) * (zp ^ 2 / s + s)) / N := by
    rw [← hRM]; field_simp; ring
  have e2 : M * (2 * ((C₁ + w + ((q : ℝ) - 1) * R * zp) / N))
      = (2 * M * (C₁ + w) + ((q : ℝ) - 1) * (M * R) * (2 * zp)) / N := by ring
  rw [e]
  have : (2 * M * (C₁ + w) + ((q : ℝ) - 1) * (M * R) * (2 * zp)) / N
      ≤ (2 * M * (C₁ + w) + ((q : ℝ) - 1) * (M * R) * (zp ^ 2 / s + s)) / N :=
    div_le_div_of_nonneg_right (by linarith) hN.le
  linarith

/-- The drift term: if the mean change of the gap `B - y` is at least `-((y^q - B^q) - Dζ + Bw)/N - err` with
`err ≤ P/N`, then `-2ζ₊·mean ≤ ((2q+2)P·ζ₊² + M²w²/P + P)/N`. -/
lemma arithQ_drift {y B D w mean err : ℝ} (hN : 0 < N) (hM1 : 1 ≤ M) (hB : 0 ≤ B) (hBM : B ≤ M)
    (hy0 : 0 ≤ y) (hyM : y ≤ M) (hD0 : 0 ≤ D) (hw : 0 ≤ w) (herr : err ≤ M ^ (q - 1) / N)
    (hmean : -((y ^ q - B ^ q) - D * (y - B) + B * w) / N - err ≤ mean) :
    -(2 * max (y - B) 0 * mean)
      ≤ ((2 * q + 2) * M ^ (q - 1) * max (y - B) 0 ^ 2 + M ^ 2 * w ^ 2 / M ^ (q - 1) + M ^ (q - 1)) / N := by
  set zp := max (y - B) 0 with hzp
  set P := M ^ (q - 1) with hP
  have hP0 : 0 < P := pow_pos (by linarith) _
  have hzp0 : 0 ≤ zp := le_max_right _ _
  have hzz : zp * (y - B) = zp ^ 2 := by
    rw [hzp]; rcases le_total (y - B) 0 with h1 | h1
    · rw [max_eq_right h1]; ring
    · rw [max_eq_left h1]; ring
  have h1 := drift_pow hB hy0 hyM q
  rw [← hzp, ← hP] at h1
  have h2 : 2 * zp * (B * w) ≤ P * zp ^ 2 + M ^ 2 * w ^ 2 / P := by
    have hBw : B * w ≤ M * w := mul_le_mul_of_nonneg_right hBM hw
    have : 2 * zp * (M * w) ≤ P * zp ^ 2 + M ^ 2 * w ^ 2 / P := by
      rw [← sub_nonneg]
      have e : P * zp ^ 2 + M ^ 2 * w ^ 2 / P - 2 * zp * (M * w) = (P * zp - M * w) ^ 2 / P := by
        field_simp; ring
      rw [e]; positivity
    nlinarith
  have h3 : 0 ≤ D * zp ^ 2 := mul_nonneg hD0 (sq_nonneg _)
  have h4 : 2 * zp * err ≤ P / N * (zp ^ 2 + 1) := by
    have : 2 * zp ≤ zp ^ 2 + 1 := by nlinarith [sq_nonneg (zp - 1)]
    have hPN : 0 ≤ P / N := by positivity
    rcases le_total 0 err with he | he
    · calc 2 * zp * err ≤ (zp ^ 2 + 1) * err := mul_le_mul_of_nonneg_right this he
        _ ≤ (zp ^ 2 + 1) * (P / N) := mul_le_mul_of_nonneg_left herr (by positivity)
        _ = _ := by ring
    · have : 2 * zp * err ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) he
      have : 0 ≤ P / N * (zp ^ 2 + 1) := by positivity
      linarith
  have hm := mul_le_mul_of_nonneg_left hmean (by linarith : (0 : ℝ) ≤ 2 * zp)
  have e1 : 2 * zp * (-((y ^ q - B ^ q) - D * (y - B) + B * w) / N - err)
      = -(2 * (zp * (y ^ q - B ^ q)) - 2 * D * (zp * (y - B)) + 2 * zp * (B * w)) / N - 2 * zp * err := by
    ring
  rw [e1, hzz] at hm
  have e2 : ((2 * q + 2) * P * zp ^ 2 + M ^ 2 * w ^ 2 / P + P) / N
      = (2 * (q * P * zp ^ 2) + (P * zp ^ 2 + M ^ 2 * w ^ 2 / P)) / N + P / N * (zp ^ 2 + 1) := by
    field_simp; ring
  rw [e2]
  have h5 : (2 * (zp * (y ^ q - B ^ q)) - 2 * D * zp ^ 2 + 2 * zp * (B * w)) / N
      ≤ (2 * (q * P * zp ^ 2) + (P * zp ^ 2 + M ^ 2 * w ^ 2 / P)) / N :=
    div_le_div_of_nonneg_right (by nlinarith) hN.le
  have e3 : -(2 * (zp * (y ^ q - B ^ q)) - 2 * D * zp ^ 2 + 2 * zp * (B * w)) / N
      = -((2 * (zp * (y ^ q - B ^ q)) - 2 * D * zp ^ 2 + 2 * zp * (B * w)) / N) := by ring
  linarith

set_option maxHeartbeats 1000000 in
/-- **The arithmetic of one bulk round at power `q`.** `B, E` are the bulk and the excess, `y, y₁` the center at
times `t, t+1`, `D` the collision statistic, `d = D + w` the schedule, `m` the number of outsiders used, `a` the
leave probability, `pk = min(1, qB^{q-1}/d)` the charge probability, `sv = 1 - a(1-pk)`, and `mU, mX, mZ` the
means of the bulk gains, bulk losses and charged excess losses. `N = n^{q-1}`. -/
theorem bulk_realQ {q : ℕ} (hq : 2 ≤ q) {n N M w s C₁ y y₁ D B E m a pk sv mU mX mZ α α' β β' : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hM1 : 1 ≤ M) (hw : 0 < w) (hwP : w ≤ M ^ (q - 1)) (hs : 0 < s)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hj : B + E ≤ M) (hy0 : 0 ≤ y) (hyM : y ≤ M)
    (hD0 : 0 ≤ D) (hDP : D ≤ M ^ (q - 1)) (hDy : D ≤ y ^ (q - 1) + C₁) (hC₁ : 0 ≤ C₁)
    (hy₁ : |y₁ - y - y * (y ^ (q - 1) - D) / N| ≤ (3 * q + 1) * M ^ (2 * q - 1) / N ^ 2)
    (hm : n - M ≤ m) (hm' : m ≤ n) (hnM : 12 * q * M ^ q ≤ N) (hnM2 : 3 * M ^ 2 ≤ n)
    (ha : a = (D + w) / N - (B + E) ^ q / (N * n)) (ha0 : 0 ≤ a)
    (hpk : pk = min 1 (q * B ^ (q - 1) / (D + w))) (hsv : sv = 1 - a * (1 - pk))
    (hmU : mU = m * (((B + E) ^ q - E ^ q) / (N * n))) (hmX : mX = B * a) (hmZ : mZ = E * (a * pk / sv))
    (hα' : 0 ≤ α')
    (hα : α' * (1 + (2 * q + 2) * M ^ (q - 1) / N) + ((q : ℝ) - 1) * M ^ (q - 1) / (s * N) ≤ α)
    (hβ : β' + α' * ((M ^ 2 * w ^ 2 / M ^ (q - 1) + 16 * q * (M * M ^ (q - 1))) / N)
        + (2 * M * (C₁ + w) + ((q : ℝ) - 1) * M ^ (q - 1) * s) / N ≤ β) :
    -E * log sv + α' * (hsq (y - B) - 2 * max (y - B) 0 * (mU - mX - mZ - (y₁ - y))
        + (2 * ((mU + mX + mZ) ^ 2 + (mU + mX + mZ)) + 2 * (y₁ - y) ^ 2)) + β'
      ≤ α * hsq (y - B) + β := by
  have hq1 : 1 ≤ q := by omega
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hM0 : 0 < M := by linarith
  have hMM : M ≤ M ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hM0.le hM1
  have hMn : M ≤ n := by linarith only [hMM, hnM2, hM0]
  set P := M ^ (q - 1) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ hM1
  have hMq : M ^ q = M * P := by rw [hP, ← pow_succ', Nat.sub_add_cancel hq1]
  have hM2q : M ^ (2 * q - 1) = M * P * P := by
    rw [hP, ← pow_succ', ← pow_add, show q - 1 + 1 + (q - 1) = 2 * q - 1 by omega]
  have hMP : P ≤ M * P := le_mul_of_one_le_left (by linarith) hM1
  have hnMP : 12 * q * (M * P) ≤ N := by rw [← hMq]; exact hnM
  have hMP0 : 0 ≤ M * P := by positivity
  have hqMPq : M * P ≤ q * (M * P) := le_mul_of_one_le_left hMP0 (by linarith)
  have hqMP : 12 * (M * P) ≤ N := by linarith only [hqMPq, hnMP]
  obtain ⟨hU1, hU2, hU0, hX1, hX2, hX0, hZ1, hZ2, hZ0, hsv12, hsv1, hx1, hx0, ha2⟩ :=
    arithQ_means (n := n) (N := N) (M := M) hq hn hN hM1 hB hE hj hD0 hw (by linarith) hMn hm hm' hnM
      ha ha0 hpk hsv hmU hmX hmZ
  rw [← hP] at hU1 hU2 hX2 hZ1 hZ2 ha2
  -- the center
  set δ := y₁ - y with hδ
  set ec := (3 * q + 1) * M ^ (2 * q - 1) / N ^ 2 with hec
  have hec' : ec = (3 * q + 1) * (M * P) * P / N ^ 2 := by rw [hec, hM2q]; ring
  have hecP : ec ≤ P / (3 * N) := by
    rw [hec', div_le_div_iff₀ (by positivity) (by positivity)]
    have : 3 * ((3 * q + 1) * (M * P)) ≤ N := by
      have e : 3 * ((3 * q + 1) * (M * P)) = 9 * (q * (M * P)) + 3 * (M * P) := by ring
      linarith only [e, hqMPq, hnMP]
    have h2 : 3 * ((3 * q + 1) * (M * P)) * (P * N) ≤ N * (P * N) :=
      mul_le_mul_of_nonneg_right this (by positivity)
    calc (3 * q + 1) * (M * P) * P * (3 * N) = 3 * ((3 * q + 1) * (M * P)) * (P * N) := by ring
      _ ≤ N * (P * N) := h2
      _ = P * N ^ 2 := by ring
  have hec0 : 0 ≤ ec := by rw [hec]; positivity
  have hyD : |y * (y ^ (q - 1) - D) / N| ≤ M * P / N := by
    rw [abs_div, abs_of_pos hN]
    apply div_le_div_of_nonneg_right _ hN.le
    rw [abs_mul, abs_of_nonneg hy0]
    have h1 : 0 ≤ y ^ (q - 1) := pow_nonneg hy0 _
    have h2 : y ^ (q - 1) ≤ P := pow_le_pow_left₀ hy0 hyM _
    have : |y ^ (q - 1) - D| ≤ P := abs_le.2 ⟨by linarith, by linarith⟩
    exact mul_le_mul hyM this (abs_nonneg _) hM0.le
  obtain ⟨c1, c2⟩ := abs_le.1 hy₁
  obtain ⟨d1, d2⟩ := abs_le.1 hyD
  have hδhi : δ ≤ y * (y ^ (q - 1) - D) / N + ec := by linarith
  have hPMP : P / (3 * N) ≤ M * P / N := by
    rw [div_le_div_iff₀ (by positivity) hN]
    have := mul_le_mul_of_nonneg_right hMP (by positivity : (0 : ℝ) ≤ 3 * N)
    have h3 : P * N ≤ P * (3 * N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith only [this, h3]
  have hδabs : |δ| ≤ 2 * (M * P) / N := by
    have e : 2 * (M * P) / N = M * P / N + M * P / N := by ring
    exact abs_le.2 ⟨by linarith only [c1, d1, hecP, hPMP, e], by linarith only [c2, d2, hecP, hPMP, e]⟩
  have hδ2 : δ ^ 2 ≤ M * P / N := by
    have h1 : δ ^ 2 ≤ (2 * (M * P) / N) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδabs 2
    have e : (2 * (M * P) / N) ^ 2 = M * P / N * (4 * (M * P) / N) := by field_simp; ring
    have h4 : 4 * (M * P) / N ≤ 1 := by rw [div_le_one hN]; linarith
    have : M * P / N * (4 * (M * P) / N) ≤ M * P / N := by
      have : 0 ≤ M * P / N := by positivity
      calc M * P / N * (4 * (M * P) / N) ≤ M * P / N * 1 := mul_le_mul_of_nonneg_left h4 this
        _ = _ := mul_one _
    linarith
  -- the mean change of the gap
  set err := M ^ 2 * P / (n * N) + 4 * q * M * P * P / N ^ 2 + ec with herr
  have herrP : err ≤ P / N := by
    have h1 : M ^ 2 * P / (n * N) ≤ P / (3 * N) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right hnM2 (by positivity : (0 : ℝ) ≤ P * N)
      calc M ^ 2 * P * (3 * N) = 3 * M ^ 2 * (P * N) := by ring
        _ ≤ n * (P * N) := this
        _ = P * (n * N) := by ring
    have h2 : 4 * q * M * P * P / N ^ 2 ≤ P / (3 * N) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 3 * (4 * q * (M * P)) ≤ N := by linarith
      have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ P * N)
      calc 4 * q * M * P * P * (3 * N) = 3 * (4 * q * (M * P)) * (P * N) := by ring
        _ ≤ N * (P * N) := this
        _ = P * N ^ 2 := by ring
    have e : P / N = P / (3 * N) + P / (3 * N) + P / (3 * N) := by field_simp; ring
    linarith only [h1, h2, hecP, e]
  have hyq : y * y ^ (q - 1) = y ^ q := by rw [← pow_succ', Nat.sub_add_cancel hq1]
  have hmean : -((y ^ q - B ^ q) - D * (y - B) + B * w) / N - err ≤ mU - mX - mZ - δ := by
    have e : (B ^ q + q * B ^ (q - 1) * E) / N - B * (D + w) / N - q * B ^ (q - 1) * E / N
        - y * (y ^ (q - 1) - D) / N = -((y ^ q - B ^ q) - D * (y - B) + B * w) / N := by
      rw [← hyq]; field_simp; ring
    linarith only [e, hU1, hX1, hZ1, hδhi]
  have hdrift := arithQ_drift (q := q) (N := N) (M := M) hN hM1 hB (by linarith) hy0 hyM hD0 hw.le
    (by rw [← hP]; exact herrP) hmean
  rw [← hP] at hdrift
  -- the second moment
  have hμ : mU + mX + mZ ≤ (3 + 2 * q) * (M * P) / N := by
    have e : (3 + 2 * q) * (M * P) / N = M * P / N + 2 * M * P / N + 2 * q * M * P / N := by ring
    linarith
  have hμ1 : mU + mX + mZ ≤ 1 := hμ.trans (by
    rw [div_le_one hN]
    have e : (3 + 2 * q) * (M * P) = 3 * (M * P) + 2 * (q * (M * P)) := by ring
    linarith only [e, hqMPq, hnMP, hMP0])
  have hsec : 2 * ((mU + mX + mZ) ^ 2 + (mU + mX + mZ)) + 2 * δ ^ 2 ≤ 15 * q * (M * P) / N := by
    have h0 : 0 ≤ mU + mX + mZ := by linarith
    have h1 : (mU + mX + mZ) ^ 2 ≤ mU + mX + mZ := by
      calc (mU + mX + mZ) ^ 2 = (mU + mX + mZ) * (mU + mX + mZ) := sq _
        _ ≤ 1 * (mU + mX + mZ) := mul_le_mul_of_nonneg_right hμ1 h0
        _ = _ := one_mul _
    have h2 : 4 * ((3 + 2 * q) * (M * P) / N) + 2 * (M * P / N) ≤ 15 * q * (M * P) / N := by
      rw [show 4 * ((3 + 2 * q) * (M * P) / N) + 2 * (M * P / N) = (14 + 8 * q) * (M * P) / N by ring]
      apply div_le_div_of_nonneg_right _ hN.le
      have e : (14 + 8 * q) * (M * P) = 14 * (M * P) + 8 * (q * (M * P)) := by ring
      have e2 : 15 * q * (M * P) = 15 * (q * (M * P)) := by ring
      have h2q : 2 * (M * P) ≤ q * (M * P) := mul_le_mul_of_nonneg_right hqr hMP0
      linarith only [e, e2, h2q]
    linarith
  -- the kill term
  have haDN : a ≤ (D + w) / N := by
    have : 0 ≤ (B + E) ^ q / (N * n) := by
      have := pow_nonneg (by linarith : 0 ≤ B + E) q; positivity
    rw [ha]; linarith only [this]
  have hkill := arithQ_kill (q := q) (N := N) (M := M) (E := E) (a := a) (pk := pk) (B := B) (C₁ := C₁)
    (w := w) (y := y) (D := D) (s := s) hq hN hM1 hE (by linarith)
    ha0 haDN hx1 hpk hw hD0 hDy hy0 hyM hC₁ hB hs
  rw [← hsv, ← hP] at hkill
  -- combine
  set zp := max (y - B) 0 with hzp
  have hh : hsq (y - B) = zp ^ 2 := rfl
  rw [hh]
  have hz2 : 0 ≤ zp ^ 2 := sq_nonneg _
  have hbody : zp ^ 2 - 2 * zp * (mU - mX - mZ - δ) + (2 * ((mU + mX + mZ) ^ 2 + (mU + mX + mZ)) + 2 * δ ^ 2)
      ≤ (1 + (2 * q + 2) * P / N) * zp ^ 2 + (M ^ 2 * w ^ 2 / P + 16 * q * (M * P)) / N := by
    have e : ((2 * q + 2) * P * zp ^ 2 + M ^ 2 * w ^ 2 / P + P) / N + 15 * q * (M * P) / N
        = (2 * q + 2) * P / N * zp ^ 2 + (M ^ 2 * w ^ 2 / P + P + 15 * q * (M * P)) / N := by ring
    have h1 : (M ^ 2 * w ^ 2 / P + P + 15 * q * (M * P)) / N ≤ (M ^ 2 * w ^ 2 / P + 16 * q * (M * P)) / N := by
      apply div_le_div_of_nonneg_right _ hN.le
      have : P ≤ q * (M * P) := hMP.trans hqMPq
      linarith
    linarith only [hdrift, hsec, e, h1]
  have h3 := mul_le_mul_of_nonneg_left hbody hα'
  have h4 : α' * ((1 + (2 * q + 2) * P / N) * zp ^ 2) + ((q : ℝ) - 1) * P / (s * N) * zp ^ 2 ≤ α * zp ^ 2 := by
    have := mul_le_mul_of_nonneg_right hα hz2
    linarith [show (α' * (1 + (2 * q + 2) * P / N) + ((q : ℝ) - 1) * P / (s * N)) * zp ^ 2
      = α' * ((1 + (2 * q + 2) * P / N) * zp ^ 2) + ((q : ℝ) - 1) * P / (s * N) * zp ^ 2 by ring]
  have e3 : α' * ((1 + (2 * q + 2) * P / N) * zp ^ 2 + (M ^ 2 * w ^ 2 / P + 16 * q * (M * P)) / N)
      = α' * ((1 + (2 * q + 2) * P / N) * zp ^ 2) + α' * ((M ^ 2 * w ^ 2 / P + 16 * q * (M * P)) / N) := by ring
  have e4 : -E * log sv + α' * (zp ^ 2 - 2 * zp * (mU - mX - mZ - δ)
        + (2 * ((mU + mX + mZ) ^ 2 + (mU + mX + mZ)) + 2 * δ ^ 2)) + β'
      = -E * log sv + α' * (zp ^ 2 - 2 * zp * (mU - mX - mZ - δ)
        + (2 * ((mU + mX + mZ) ^ 2 + (mU + mX + mZ)) + 2 * δ ^ 2)) + β' := rfl
  linarith only [h3, h4, e3, hkill, hβ]

end arith

end ReportFacts.TiltQ

import ReportFacts.SupportIncrement

/-!
# Deterministic steps of Lemma `lem:supportincrement` at power `q`

Normalized variables: `M = m/n`, `B = b/n` (largest label `m`, increment `b`), `q ≥ 3`, `200qB ≤ M`, `M² ≤ B`
(this is `m² ≤ n` with `b ≥ 1`), `4M ≤ 1`.

* `pow_sub_pow_bounds`: `(k+1)c^k(a-c) ≤ a^{k+1} - c^{k+1} ≤ (k+1)a^k(a-c)` for `0 ≤ c ≤ a`.
* `pow_add_le_q`, `pow_sub_ge_q`: `(m+x)^k ≤ (1 + 2kx/m)m^k` when `kx ≤ m`, and `(1 - kx/m)m^k ≤ (m-x)^k`.
* `KPn`: the drift exponent of the low-`S` phase, `≤ -3(B²/M)M^{q-1}` with `λ = B/(2M)`.
* `KQn`: the drift exponent of the tilted scalar chain, `≤ -50(B²/M)M^{q-1}` with `λ = B/M`.
* `tilt_ratio_n`: one tilted trial costs `1 + (ψ₁-p₀)²/(p₀(1-p₀)) ≤ 1 + 4500q²(B²/M)M^{q-1}`.
* `many_near_top_q`: if all labels are below `J = m + b` and `∑N_i^q > n(m-8b)^{q-1}`, the labels of size
  `≥ m - 16b` hold at least `n/3` agents.
* `witness_failure_q`: the product of the separate chances.
-/

open Real Finset

namespace ReportFacts.SupportQ

/-- **Mean value bounds for powers.** -/
lemma pow_sub_pow_bounds {a c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a) (k : ℕ) :
    ((k : ℝ) + 1) * c ^ k * (a - c) ≤ a ^ (k + 1) - c ^ (k + 1) ∧
      a ^ (k + 1) - c ^ (k + 1) ≤ ((k : ℝ) + 1) * a ^ k * (a - c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have ha : 0 ≤ a := hc.trans hca
    have hd : 0 ≤ a - c := by linarith
    have hck : c ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hc hca _
    have hck0 : 0 ≤ c ^ k := pow_nonneg hc k
    have e : a ^ (k + 1 + 1) - c ^ (k + 1 + 1)
        = a * (a ^ (k + 1) - c ^ (k + 1)) + c ^ (k + 1) * (a - c) := by ring
    rw [e]
    push_cast
    constructor
    · have h3 := mul_le_mul_of_nonneg_left h1 ha
      have h4 : c * (((k : ℝ) + 1) * c ^ k * (a - c)) ≤ a * (((k : ℝ) + 1) * c ^ k * (a - c)) :=
        mul_le_mul_of_nonneg_right hca (by positivity)
      have e2 : c * (((k : ℝ) + 1) * c ^ k * (a - c)) = ((k : ℝ) + 1) * c ^ (k + 1) * (a - c) := by ring
      nlinarith
    · have h3 := mul_le_mul_of_nonneg_left h2 ha
      have h4 : c ^ (k + 1) * (a - c) ≤ a ^ (k + 1) * (a - c) := mul_le_mul_of_nonneg_right hck hd
      have e2 : a * (((k : ℝ) + 1) * a ^ k * (a - c)) = ((k : ℝ) + 1) * a ^ (k + 1) * (a - c) := by ring
      nlinarith

/-- `(m+x)^k ≤ (1 + 2kx/m)·m^k` when `0 ≤ x`, `kx ≤ m`. -/
lemma pow_add_le_q {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (k : ℕ) (hk : k * x ≤ m) :
    (m + x) ^ k ≤ (1 + 2 * k * x / m) * m ^ k := by
  have e : m + x = m * (1 + x / m) := by field_simp
  rw [e, mul_pow, mul_comm (m ^ k)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hy0 : 0 ≤ k * (x / m) := by positivity
  have hy1 : k * (x / m) ≤ 1 := by rw [← mul_div_assoc, div_le_one hm]; exact hk
  have h1 := one_add_pow_le_exp (x := x / m) (by positivity) k
  have h2 := abs_exp_sub_one_sub_id_le (x := k * (x / m)) (by rw [abs_of_nonneg hy0]; exact hy1)
  have h3 := (abs_le.1 h2).2
  have h4 : (k * (x / m)) ^ 2 ≤ k * (x / m) := by nlinarith
  have e2 : 2 * k * x / m = 2 * (k * (x / m)) := by ring
  rw [e2]
  linarith

/-- `(1 - kx/m)·m^k ≤ (m-x)^k` for `0 ≤ x ≤ m` (Bernoulli). -/
lemma pow_sub_ge_q {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hxm : x ≤ m) (k : ℕ) :
    (1 - k * x / m) * m ^ k ≤ (m - x) ^ k := by
  have e : m - x = m * (1 + -(x / m)) := by field_simp; ring
  rw [e, mul_pow, mul_comm (m ^ k)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hxm' : x / m ≤ 1 := (div_le_one hm).2 hxm
  have := one_add_mul_le_pow (a := -(x / m)) (by have : 0 ≤ x / m := by positivity
                                                 linarith) k
  have e2 : 1 - k * x / m = 1 + k * -(x / m) := by ring
  rw [e2]; exact this

/-- **The exponent of the low-`S` drift phase**, normalized. With `λ = B/(2M)`:
`-(1-M-B)(M-B)^q(1-e^{-λ}) + (M+B)(M-8B)^{q-1}(e^λ-1) ≤ -3(B²/M)M^{q-1}`. -/
lemma KPn {q : ℕ} (hq : 3 ≤ q) {M B : ℝ} (hB0 : 0 < B) (hbm : 200 * q * B ≤ M) (hMB : M ^ 2 ≤ B)
    (hM4 : 4 * M ≤ 1) :
    -(1 - M - B) * (M - B) ^ q * (1 - exp (-(B / (2 * M))))
      + (M + B) * (M - 8 * B) ^ (q - 1) * (exp (B / (2 * M)) - 1) ≤ -3 * (B ^ 2 / M) * M ^ (q - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hq1 : r + 2 - 1 = r + 1 := by omega
  rw [hq1]
  have hqR : ((r + 2 : ℕ) : ℝ) = r + 2 := by push_cast; ring
  rw [hqR] at hbm
  have hBM : 600 * B ≤ M := by nlinarith [mul_le_mul_of_nonneg_right hr hB0.le]
  have hM0 : 0 < M := by linarith
  have hMB1 : M + B ≤ 1 / 2 := by linarith
  set P := M ^ r with hP
  have hP0 : 0 < P := by positivity
  have hP1 : M ^ (r + 1) = M * P := by rw [pow_succ]; ring
  have hP2 : M ^ (r + 2) = M ^ 2 * P := by rw [pow_add]; ring
  have h8 : 8 * B ≤ M := by linarith
  -- `(M-8B)^{r+1} ≥ 0.96 M^{r+1}`
  have hlow := pow_sub_ge_q hM0 (by linarith : (0 : ℝ) ≤ 8 * B) h8 (r + 1)
  have hfrac : ((r + 1 : ℕ) : ℝ) * (8 * B) / M ≤ 0.04 := by
    rw [div_le_iff₀ hM0]; push_cast; nlinarith
  have hlow' : 0.96 * (M * P) ≤ (M - 8 * B) ^ (r + 1) := by
    rw [← hP1]; nlinarith [pow_pos hM0 (r + 1)]
  -- mean value
  obtain ⟨hmv, -⟩ := pow_sub_pow_bounds (a := M - B) (c := M - 8 * B) (by linarith) (by linarith) (r + 1)
  have hupA : (M - B) ^ (r + 2) ≤ M ^ 2 * P := by
    rw [← hP2]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hupB : (M - 8 * B) ^ (r + 1) ≤ M * P := by
    rw [← hP1]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
  set X := (M - 8 * B) ^ (r + 1) with hX
  set Y := (M - B) ^ (r + 2) with hY
  -- `E = Y - (M+B)X ≥ 11 B M P`
  have hmv' : ((r + 1 : ℕ) : ℝ) + 1 = r + 2 := by push_cast; ring
  rw [hmv'] at hmv
  have hE : 11 * B * (M * P) ≤ Y - (M + B) * X := by
    have e : M - B - (M - 8 * B) = 7 * B := by ring
    rw [e] at hmv
    have hY' : Y - (M - 8 * B) ^ (r + 1 + 1) = Y - (M - 8 * B) * X := by
      rw [hX, pow_succ]; ring
    have h1 : (r + 2) * X * (7 * B) ≤ Y - (M - 8 * B) * X := by rw [← hY']; exact hmv
    have hX0 : 0 ≤ X := pow_nonneg (by linarith) _
    have h2 : 12 * B * X ≤ (r + 2) * X * (7 * B) - 9 * B * X := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hr) hB0.le) hX0]
    nlinarith
  have hX0 : 0 ≤ X := pow_nonneg (by linarith) _
  have hY0 : 0 ≤ Y := pow_nonneg (by linarith) _
  set A := (1 - M - B) * Y
  set Bt := (M + B) * X
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) hY0
  have hBt0 : 0 ≤ Bt := mul_nonneg (by linarith) hX0
  have hAB : 9 * B * (M * P) ≤ A - Bt := by
    have h1 : (M + B) * Y ≤ 2 * M * (M ^ 2 * P) :=
      mul_le_mul (by linarith) hupA hY0 (by linarith)
    have h2 : 2 * M * (M ^ 2 * P) ≤ 2 * B * (M * P) := by
      have := mul_le_mul_of_nonneg_right hMB (by positivity : (0 : ℝ) ≤ 2 * M * P)
      nlinarith
    have e : A - Bt = (Y - (M + B) * X) - (M + B) * Y := by simp only [A, Bt]; ring
    rw [e]; linarith
  have hApB : A + Bt ≤ 3 * (M ^ 2 * P) := by
    have h1 : A ≤ M ^ 2 * P := by
      have : A ≤ 1 * Y := mul_le_mul_of_nonneg_right (by linarith) hY0
      linarith
    have h2 : Bt ≤ 2 * M * (M * P) := mul_le_mul (by linarith) hupB hX0 (by linarith)
    have h3 : 2 * M * (M * P) = 2 * (M ^ 2 * P) := by ring
    linarith
  have hl0 : 0 ≤ B / (2 * M) := by positivity
  have hl1 : B / (2 * M) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hK := K_le hl0 hl1 hA0 hBt0
  have hlin : B / (2 * M) * (9 * B * (M * P)) = 4.5 * B ^ 2 * P := by field_simp; ring
  have hquad : (B / (2 * M)) ^ 2 * (3 * (M ^ 2 * P)) = 0.75 * B ^ 2 * P := by field_simp; ring
  have h1 := mul_le_mul_of_nonneg_left hAB hl0
  have h2 := mul_le_mul_of_nonneg_left hApB (sq_nonneg (B / (2 * M)))
  have eL : -(1 - M - B) * Y * (1 - exp (-(B / (2 * M)))) + (M + B) * X * (exp (B / (2 * M)) - 1)
      = -A * (1 - exp (-(B / (2 * M)))) + Bt * (exp (B / (2 * M)) - 1) := by simp only [A, Bt]; ring
  have eR : -3 * (B ^ 2 / M) * M ^ (r + 1) = -3 * B ^ 2 * P := by rw [hP1]; field_simp
  rw [eL, eR]
  have : 0 ≤ B ^ 2 * P := by positivity
  linarith

/-- **The exponent under the tilt**, normalized. With `λ = B/M`:
`-(1-M-B)(M+20B)^q(1-e^{-λ}) + (M+B)(M+B)^{q-1}(e^λ-1) ≤ -50(B²/M)M^{q-1}`. -/
lemma KQn {q : ℕ} (hq : 3 ≤ q) {M B : ℝ} (hB0 : 0 < B) (hbm : 200 * q * B ≤ M) (hMB : M ^ 2 ≤ B)
    (hM4 : 4 * M ≤ 1) :
    -(1 - M - B) * (M + 20 * B) ^ q * (1 - exp (-(B / M)))
      + (M + B) * (M + B) ^ (q - 1) * (exp (B / M) - 1) ≤ -50 * (B ^ 2 / M) * M ^ (q - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hq1 : r + 2 - 1 = r + 1 := by omega
  rw [hq1]
  have hqR : ((r + 2 : ℕ) : ℝ) = r + 2 := by push_cast; ring
  rw [hqR] at hbm
  have hBM : 600 * B ≤ M := by nlinarith [mul_le_mul_of_nonneg_right hr hB0.le]
  have hM0 : 0 < M := by linarith
  have hMB1 : M + B ≤ 1 / 2 := by linarith
  set P := M ^ r with hP
  have hP0 : 0 < P := by positivity
  have hP1 : M ^ (r + 1) = M * P := by rw [pow_succ]; ring
  have hP2 : M ^ (r + 2) = M ^ 2 * P := by rw [pow_add]; ring
  -- `(M+20B)^{r+2} ≤ 1.2 M^{r+2}`
  have hup := pow_add_le_q hM0 (by linarith : (0 : ℝ) ≤ 20 * B) (r + 2)
    (by push_cast; nlinarith)
  have hfrac : 2 * ((r + 2 : ℕ) : ℝ) * (20 * B) / M ≤ 0.2 := by
    rw [div_le_iff₀ hM0]; push_cast; nlinarith
  have hup' : (M + 20 * B) ^ (r + 2) ≤ 1.2 * (M ^ 2 * P) := by
    rw [← hP2]; nlinarith [pow_pos hM0 (r + 2)]
  have hJup : (M + B) ^ (r + 2) ≤ 1.2 * (M ^ 2 * P) :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans hup'
  -- mean value
  obtain ⟨hmv, -⟩ := pow_sub_pow_bounds (a := M + 20 * B) (c := M + B) (by linarith) (by linarith) (r + 1)
  have hmv' : ((r + 1 : ℕ) : ℝ) + 1 = r + 2 := by push_cast; ring
  rw [hmv'] at hmv
  have hJr : M * P ≤ (M + B) ^ (r + 1) := by
    rw [← hP1]; exact pow_le_pow_left₀ hM0.le (by linarith) _
  have hdiff : 57 * B * (M * P) ≤ (M + 20 * B) ^ (r + 2) - (M + B) ^ (r + 2) := by
    have e : M + 20 * B - (M + B) = 19 * B := by ring
    rw [e] at hmv
    have : 57 * B * (M * P) ≤ (r + 2) * (M + B) ^ (r + 1) * (19 * B) := by
      have h3 : (3 : ℝ) ≤ r + 2 := by linarith
      have := mul_le_mul h3 hJr (by positivity) (by linarith)
      nlinarith
    linarith
  have eBt : (M + B) * (M + B) ^ (r + 1) = (M + B) ^ (r + 2) := by ring
  rw [eBt]
  generalize hY : (M + 20 * B) ^ (r + 2) = Y at hup' hdiff ⊢
  generalize hZ : (M + B) ^ (r + 2) = Z at hJup hdiff ⊢
  have hY0 : 0 ≤ Y := by rw [← hY]; positivity
  have hZ0 : 0 ≤ Z := by rw [← hZ]; positivity
  have hA0 : 0 ≤ (1 - M - B) * Y := mul_nonneg (by linarith) hY0
  have hAB : 54 * B * (M * P) ≤ (1 - M - B) * Y - Z := by
    have h1 : (M + B) * Y ≤ 2 * M * (1.2 * (M ^ 2 * P)) :=
      mul_le_mul (by linarith) hup' hY0 (by linarith)
    have h2 : 2 * M * (1.2 * (M ^ 2 * P)) ≤ 2.4 * B * (M * P) := by
      have := mul_le_mul_of_nonneg_right hMB (by positivity : (0 : ℝ) ≤ 2.4 * M * P)
      linarith
    have e : (1 - M - B) * Y - Z = (Y - Z) - (M + B) * Y := by ring
    have : 0 ≤ B * (M * P) := by positivity
    rw [e]; linarith
  have hApB : (1 - M - B) * Y + Z ≤ 3 * (M ^ 2 * P) := by
    have h1 : (1 - M - B) * Y ≤ Y := by
      have : (1 - M - B) * Y ≤ 1 * Y := mul_le_mul_of_nonneg_right (by linarith) hY0
      linarith
    linarith
  have hl0 : 0 ≤ B / M := by positivity
  have hl1 : B / M ≤ 1 := (div_le_one hM0).2 (by linarith)
  have hK := K_le hl0 hl1 hA0 hZ0
  have h1 := mul_le_mul_of_nonneg_left hAB hl0
  have h2 := mul_le_mul_of_nonneg_left hApB (sq_nonneg (B / M))
  have hlin : B / M * (54 * B * (M * P)) = 54 * B ^ 2 * P := by field_simp
  have hquad : (B / M) ^ 2 * (3 * (M ^ 2 * P)) = 3 * B ^ 2 * P := by field_simp
  have eR : -50 * (B ^ 2 / M) * M ^ (r + 1) = -50 * B ^ 2 * P := by rw [hP1]; field_simp
  rw [eR]
  have : 0 ≤ B ^ 2 * P := by positivity
  have eL : -(1 - M - B) * Y * (1 - exp (-(B / M))) = -((1 - M - B) * Y) * (1 - exp (-(B / M))) := by ring
  rw [eL]
  linarith

/-- **One tilted trial**, normalized: for `M - 17B ≤ u ≤ M + B`, `p₀ = u^q ∈ (0,1)` and raising it to
`ψ₁ = (M+20B)^q` costs `1 + (ψ₁-p₀)²/(p₀(1-p₀)) ≤ 1 + 4500q²(B²/M)M^{q-1}`. -/
lemma tilt_ratio_n {q : ℕ} (hq : 3 ≤ q) {M B u : ℝ} (hB0 : 0 < B) (hbm : 200 * q * B ≤ M)
    (hM4 : 4 * M ≤ 1) (hu1 : M - 17 * B ≤ u) (hu2 : u ≤ M + B) :
    0 < u ^ q ∧ u ^ q < 1 ∧
      1 + ((M + 20 * B) ^ q - u ^ q) ^ 2 / (u ^ q * (1 - u ^ q))
        ≤ 1 + 4500 * (q : ℝ) ^ 2 * (B ^ 2 / M) * M ^ (q - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hq1 : r + 2 - 1 = r + 1 := by omega
  rw [hq1]
  have hqR : ((r + 2 : ℕ) : ℝ) = r + 2 := by push_cast; ring
  rw [hqR] at hbm ⊢
  have hBM : 600 * B ≤ M := by nlinarith [mul_le_mul_of_nonneg_right hr hB0.le]
  have hM0 : 0 < M := by linarith
  set P := M ^ r with hP
  have hP0 : 0 < P := by positivity
  have hP1 : M ^ (r + 1) = M * P := by rw [pow_succ]; ring
  have hP2 : M ^ (r + 2) = M ^ 2 * P := by rw [pow_add]; ring
  have hu0 : 0 < u := by linarith
  have hu12 : u ≤ 1 / 2 := by linarith
  -- `p₀ ≥ 0.9 M²P`
  have hlow := pow_sub_ge_q hM0 (by linarith : (0 : ℝ) ≤ 17 * B) (by linarith) (r + 2)
  have hfrac : ((r + 2 : ℕ) : ℝ) * (17 * B) / M ≤ 0.1 := by
    rw [div_le_iff₀ hM0]; push_cast; linarith
  have hp0 : 0.9 * (M ^ 2 * P) ≤ u ^ (r + 2) := by
    have h1 : 0.9 * (M ^ 2 * P) ≤ (M - 17 * B) ^ (r + 2) := by
      rw [← hP2]
      have := mul_le_mul_of_nonneg_right hfrac (pow_pos hM0 (r + 2)).le
      linarith
    exact h1.trans (pow_le_pow_left₀ (by linarith) hu1 _)
  have hp1 : u ^ (r + 2) ≤ 1 / 2 := by
    have : u ^ (r + 2) ≤ u := pow_le_of_le_one hu0.le (by linarith) (by omega)
    linarith
  have hpos : 0 < u ^ (r + 2) := by positivity
  -- `ψ₁ - p₀ ≤ 44.4 q B M P`
  have hup := pow_add_le_q hM0 (by linarith : (0 : ℝ) ≤ 20 * B) (r + 1) (by push_cast; linarith)
  have hfrac2 : 2 * ((r + 1 : ℕ) : ℝ) * (20 * B) / M ≤ 0.2 := by
    rw [div_le_iff₀ hM0]; push_cast; linarith
  have hup' : (M + 20 * B) ^ (r + 1) ≤ 1.2 * (M * P) := by
    rw [← hP1]
    have := mul_le_mul_of_nonneg_right hfrac2 (pow_pos hM0 (r + 1)).le
    linarith
  obtain ⟨-, hmv⟩ := pow_sub_pow_bounds (a := M + 20 * B) (c := M - 17 * B) (by linarith) (by linarith) (r + 1)
  have hmv' : ((r + 1 : ℕ) : ℝ) + 1 = r + 2 := by push_cast; ring
  rw [hmv'] at hmv
  have hd0 : 0 ≤ (M + 20 * B) ^ (r + 2) - u ^ (r + 2) := by
    have := pow_le_pow_left₀ hu0.le (by linarith : u ≤ M + 20 * B) (r + 2); linarith
  have hd1 : (M + 20 * B) ^ (r + 2) - u ^ (r + 2) ≤ 44.4 * (r + 2) * B * (M * P) := by
    have h1 : (M - 17 * B) ^ (r + 2) ≤ u ^ (r + 2) := pow_le_pow_left₀ (by linarith) hu1 _
    have e : M + 20 * B - (M - 17 * B) = 37 * B := by ring
    rw [e] at hmv
    have h2 : (r + 2) * (M + 20 * B) ^ (r + 1) * (37 * B) ≤ (r + 2) * (1.2 * (M * P)) * (37 * B) := by
      gcongr
    have e2 : ((r : ℝ) + 2) * (1.2 * (M * P)) * (37 * B) = 44.4 * (r + 2) * B * (M * P) := by ring
    linarith
  have hsq : ((M + 20 * B) ^ (r + 2) - u ^ (r + 2)) ^ 2 ≤ (44.4 * (r + 2) * B * (M * P)) ^ 2 :=
    pow_le_pow_left₀ hd0 hd1 2
  have hvar : 0.45 * (M ^ 2 * P) ≤ u ^ (r + 2) * (1 - u ^ (r + 2)) := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - u ^ (r + 2) by linarith) hpos.le
    linarith
  have hvpos : 0 < u ^ (r + 2) * (1 - u ^ (r + 2)) := by
    have : 0 < M ^ 2 * P := by positivity
    linarith
  refine ⟨hpos, by linarith, ?_⟩
  have eR : 4500 * ((r : ℝ) + 2) ^ 2 * (B ^ 2 / M) * M ^ (r + 1) = 4500 * (r + 2) ^ 2 * B ^ 2 * P := by
    rw [hP1]; field_simp
  rw [eR]
  have : ((M + 20 * B) ^ (r + 2) - u ^ (r + 2)) ^ 2 / (u ^ (r + 2) * (1 - u ^ (r + 2)))
      ≤ 4500 * (r + 2) ^ 2 * B ^ 2 * P := by
    rw [div_le_iff₀ hvpos]
    have h1 : (44.4 * (r + 2) * B * (M * P)) ^ 2 = 1971.36 * (r + 2) ^ 2 * B ^ 2 * P * (M ^ 2 * P) := by ring
    have h2 := mul_le_mul_of_nonneg_left hvar (by positivity : (0 : ℝ) ≤ 4500 * (r + 2) ^ 2 * B ^ 2 * P)
    have h3 : 0 ≤ ((r : ℝ) + 2) ^ 2 * B ^ 2 * P * (M ^ 2 * P) := by positivity
    linarith
  linarith

/-- **The mass near the top.** Label sizes `0 ≤ N_i ≤ J = m + b` with total `n`, `200qb ≤ m`, and
`∑ N_i^q > n(m-8b)^{q-1}`: the labels of size at least `m - 16b` hold at least `n/3` agents. -/
theorem many_near_top_q {ι : Type*} [Fintype ι] (N : ι → ℝ) {q : ℕ} (hq : 3 ≤ q) {n m b : ℝ}
    (hn : 0 < n) (hb : 0 < b) (hbm : 200 * q * b ≤ m)
    (hN0 : ∀ i, 0 ≤ N i) (hNJ : ∀ i, N i ≤ m + b) (hmass : ∑ i, N i = n)
    (hS : n * (m - 8 * b) ^ (q - 1) < ∑ i, N i ^ q) :
    n / 3 ≤ ∑ i ∈ Finset.univ.filter (fun i => m - 16 * b ≤ N i), N i := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hq1 : r + 2 - 1 = r + 1 := by omega
  rw [hq1] at hS
  have hqR : ((r + 2 : ℕ) : ℝ) = r + 2 := by push_cast; ring
  rw [hqR] at hbm
  set k := m - 16 * b with hk
  set J := m + b with hJ
  have hk0 : 0 ≤ k := by nlinarith
  have hm0 : 0 < m := by nlinarith
  set S := ∑ i ∈ Finset.univ.filter (fun i => k ≤ N i), N i
  have hsplit : ∑ i, N i ^ (r + 2) ≤ J ^ (r + 1) * S + k ^ (r + 1) * (n - S) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => k ≤ N i) (fun i => N i ^ (r + 2))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => k ≤ N i) N).symm
    have h3 : ∑ i ∈ Finset.univ.filter (fun i => k ≤ N i), N i ^ (r + 2) ≤ J ^ (r + 1) * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [pow_succ', mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hN0 i) (hNJ i) _) (hN0 i)
    have h4 : ∑ i ∈ Finset.univ.filter (fun i => ¬ k ≤ N i), N i ^ (r + 2)
        ≤ k ^ (r + 1) * ∑ i ∈ Finset.univ.filter (fun i => ¬ k ≤ N i), N i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have := (Finset.mem_filter.1 hi).2
      rw [pow_succ', mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hN0 i) (le_of_lt (not_le.1 this)) _) (hN0 i)
    rw [hmass] at h2
    have : ∑ i ∈ Finset.univ.filter (fun i => ¬ k ≤ N i), N i = n - S := by linarith
    rw [this] at h4
    linarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hN0 i
  have hlt : n * ((m - 8 * b) ^ (r + 1) - k ^ (r + 1)) < S * (J ^ (r + 1) - k ^ (r + 1)) := by nlinarith
  obtain ⟨hlo, -⟩ := pow_sub_pow_bounds (a := m - 8 * b) (c := k) hk0 (by linarith) r
  obtain ⟨-, hhi⟩ := pow_sub_pow_bounds (a := J) (c := k) hk0 (by linarith) r
  have e1 : m - 8 * b - k = 8 * b := by ring
  have e2 : J - k = 17 * b := by ring
  rw [e1] at hlo; rw [e2] at hhi
  -- `k^r ≥ 0.9 J^r`
  have hJ0 : 0 < J := by linarith
  have hkJ := pow_sub_ge_q hJ0 (by linarith : (0 : ℝ) ≤ 17 * b) (by linarith) r
  have hJk : J - 17 * b = k := by ring
  rw [hJk] at hkJ
  have hfrac : (r : ℝ) * (17 * b) / J ≤ 0.1 := by rw [div_le_iff₀ hJ0]; nlinarith
  have hkr : 0.9 * J ^ r ≤ k ^ r := by nlinarith [pow_pos hJ0 r]
  have hJr : 0 < J ^ r := pow_pos hJ0 r
  have hA : n * (((r : ℝ) + 1) * k ^ r * (8 * b)) < S * (((r : ℝ) + 1) * J ^ r * (17 * b)) := by
    have h1 := mul_le_mul_of_nonneg_left hlo hn.le
    have h2 := mul_le_mul_of_nonneg_left hhi hS0
    linarith
  have hpos : 0 < ((r : ℝ) + 1) * b := by positivity
  have hB : n * (8 * k ^ r) < S * (17 * J ^ r) := by
    have e3 : n * (((r : ℝ) + 1) * k ^ r * (8 * b)) = ((r + 1) * b) * (n * (8 * k ^ r)) := by ring
    have e4 : S * (((r : ℝ) + 1) * J ^ r * (17 * b)) = ((r + 1) * b) * (S * (17 * J ^ r)) := by ring
    rw [e3, e4] at hA
    exact lt_of_mul_lt_mul_left hA hpos.le
  nlinarith

/-- **The separate chances multiply.** If the labels in `I` hold at least `n/3` agents, each fewer than `J`,
and each succeeds with probability at least `n^{-1/4}`, then `∏(1-p_i) ≤ exp(-n^{3/4}/(3J))`. -/
theorem witness_failure_q {ι : Type*} (I : Finset ι) (s p : ι → ℝ) {n J : ℝ} (hn : 0 < n) (hJ : 0 < J)
    (hmass : n / 3 ≤ ∑ i ∈ I, s i) (hs : ∀ i ∈ I, s i ≤ J)
    (hp : ∀ i ∈ I, n ^ (-(1 / 4 : ℝ)) ≤ p i) (hp1 : ∀ i ∈ I, p i ≤ 1) :
    ∏ i ∈ I, (1 - p i) ≤ exp (-(n ^ (3 / 4 : ℝ) / (3 * J))) := by
  have hcard : n / (3 * J) ≤ I.card := by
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
  calc n * n ^ (-(1 / 4 : ℝ)) / (3 * J) = n / (3 * J) * n ^ (-(1 / 4 : ℝ)) := by ring
    _ ≤ I.card * n ^ (-(1 / 4 : ℝ)) := mul_le_mul_of_nonneg_right hcard hq0.le

end ReportFacts.SupportQ

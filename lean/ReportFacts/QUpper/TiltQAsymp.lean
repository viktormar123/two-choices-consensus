import ReportFacts.QUpper.TiltQExplicit
import ReportFacts.TiltAsymp

/-!
# Lemma `lem:tilt` at power `q`: the asymptotic estimates

With `ℓ = log n`, `M = Kℓ`, `w = ℓ^{q-2}·s`, `C₁' = C₁ℓ^{q-2}` and `H·ℓ^{q-1} ≤ U·n^{q-1}`:

* `price_boundQ`: the Jensen price `α₀ + H·Bc` is at most `A + Q·s` with `A = e^{(4q+4)UK^{q-1}}`, when
  `ℓ ≤ s²` (in `tiltQ`, `s = ℓ^{3/4}`, so the price is `O(ℓ^{3/4})`);
* `time_boundQ`: the excess has enough time, `n^q/(n-J)·c/ℓ^{q-1} + (J-1) ≤ H`;
* `error_boundQ`: the error terms are at most `9UK^{2q}ℓ^{q+1}/n`.
-/

open Real

namespace ReportFacts.TiltQ

set_option maxHeartbeats 1000000 in
/-- **The Jensen price of the bulk is `O(s)`.** -/
lemma price_boundQ {q : ℕ} (hq : 3 ≤ q) {N ℓ K U C₁ s : ℝ} {H : ℕ} (hN : 0 < N) (hℓ : 1 ≤ ℓ) (hK : 1 ≤ K)
    (hU : 0 ≤ U) (hC₁ : 0 ≤ C₁) (hs : 1 ≤ s) (hℓs : ℓ ≤ s ^ 2) (hH : (H : ℝ) * ℓ ^ (q - 1) ≤ U * N) :
    alphaQ q N (K * ℓ) s H 0 + H * BcQ q N (K * ℓ) (ℓ ^ (q - 2) * s) s (C₁ * ℓ ^ (q - 2)) H
      ≤ exp ((4 * q + 4) * U * K ^ (q - 1))
        + (exp ((4 * q + 4) * U * K ^ (q - 1)) * U * (1 + 16 * q * K ^ q) + 2 * U * K * (C₁ + 1)
          + ((q : ℝ) - 1) * U * K ^ (q - 1)) * s := by
  have hq1 : 1 ≤ q := by omega
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hℓ0 : 0 < ℓ := by linarith
  have hK0 : 0 < K := by linarith
  have hs0 : 0 < s := by linarith
  set A := exp ((4 * q + 4) * U * K ^ (q - 1)) with hA
  have hA0 : 0 < A := exp_pos _
  set L := ℓ ^ (q - 1) with hL
  have hL0 : 0 < L := by positivity
  set X := (H : ℝ) * L / N with hX
  have hX0 : 0 ≤ X := by positivity
  have hXU : X ≤ U := by rw [hX, div_le_iff₀ hN]; exact hH
  set M := K * ℓ with hM
  set P := M ^ (q - 1) with hP
  have hPKL : P = K ^ (q - 1) * L := by rw [hP, hM, mul_pow]
  have hKq : K * K ^ (q - 1) = K ^ q := by rw [← pow_succ', Nat.sub_add_cancel hq1]
  have hKq1 : 0 < K ^ (q - 1) := by positivity
  -- the weight
  have hα : alphaQ q N M s H 0 ≤ A / s := by
    unfold alphaQ
    rw [Nat.sub_zero]
    have hx : 0 ≤ 2 * ((2 * q + 2) * P / N) := by positivity
    have h1 : (1 + 2 * ((2 * q + 2) * P / N)) ^ H ≤ exp (H * (2 * ((2 * q + 2) * P / N))) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (2 * ((2 * q + 2) * P / N))]) H
    have h2 : (H : ℝ) * (2 * ((2 * q + 2) * P / N)) ≤ (4 * q + 4) * U * K ^ (q - 1) := by
      have e : (H : ℝ) * (2 * ((2 * q + 2) * P / N)) = (4 * q + 4) * K ^ (q - 1) * X := by
        rw [hX, hPKL]; field_simp; ring
      rw [e]
      have : (4 * q + 4) * K ^ (q - 1) * X ≤ (4 * q + 4) * K ^ (q - 1) * U :=
        mul_le_mul_of_nonneg_left hXU (by positivity)
      linarith
    have h3 := (h1.trans (exp_le_exp.mpr h2))
    rw [← hA] at h3
    calc 1 / s * (1 + 2 * ((2 * q + 2) * P / N)) ^ H ≤ 1 / s * A := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = A / s := by ring
  have hα0 : 0 ≤ alphaQ q N M s H 0 := by unfold alphaQ; positivity
  -- the drift part
  have hw2 : M ^ 2 * (ℓ ^ (q - 2) * s) ^ 2 / P ≤ L * s ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hl : ℓ ^ 2 * (ℓ ^ (q - 2)) ^ 2 = L * L := by
      rw [hL, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have hK2 : K ^ 2 ≤ K ^ (q - 1) := pow_le_pow_right₀ hK (by omega)
    have e1 : M ^ 2 * (ℓ ^ (q - 2) * s) ^ 2 = K ^ 2 * (L * L) * s ^ 2 := by rw [hM, ← hl]; ring
    have e2 : L * s ^ 2 * P = K ^ (q - 1) * (L * L) * s ^ 2 := by rw [hPKL]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 (by positivity)) (by positivity)
  have hMP : M * P = K ^ q * ℓ * L := by rw [hPKL, hM, ← hKq]; ring
  have hD1 : (H : ℝ) * ((M ^ 2 * (ℓ ^ (q - 2) * s) ^ 2 / P + 16 * q * (M * P)) / N)
      ≤ U * s ^ 2 + 16 * q * U * K ^ q * ℓ := by
    have e : (H : ℝ) * ((M ^ 2 * (ℓ ^ (q - 2) * s) ^ 2 / P + 16 * q * (M * P)) / N)
        = H * (M ^ 2 * (ℓ ^ (q - 2) * s) ^ 2 / P) / N + 16 * q * K ^ q * ℓ * X := by
      rw [hX, hMP]; field_simp
    rw [e]
    have h1 : (H : ℝ) * (M ^ 2 * (ℓ ^ (q - 2) * s) ^ 2 / P) / N ≤ X * s ^ 2 := by
      have : (H : ℝ) * (M ^ 2 * (ℓ ^ (q - 2) * s) ^ 2 / P) ≤ H * (L * s ^ 2) :=
        mul_le_mul_of_nonneg_left hw2 (Nat.cast_nonneg _)
      calc (H : ℝ) * (M ^ 2 * (ℓ ^ (q - 2) * s) ^ 2 / P) / N ≤ H * (L * s ^ 2) / N :=
            div_le_div_of_nonneg_right this hN.le
        _ = X * s ^ 2 := by rw [hX]; ring
    have h2 : X * s ^ 2 ≤ U * s ^ 2 := mul_le_mul_of_nonneg_right hXU (by positivity)
    have h3 : 16 * q * K ^ q * ℓ * X ≤ 16 * q * K ^ q * ℓ * U := mul_le_mul_of_nonneg_left hXU (by positivity)
    nlinarith
  have hD2 : alphaQ q N M s H 0 * ((H : ℝ) * ((M ^ 2 * (ℓ ^ (q - 2) * s) ^ 2 / P + 16 * q * (M * P)) / N))
      ≤ A * U * (1 + 16 * q * K ^ q) * s := by
    have h0 : 0 ≤ (H : ℝ) * ((M ^ 2 * (ℓ ^ (q - 2) * s) ^ 2 / P + 16 * q * (M * P)) / N) := by positivity
    have h1 := mul_le_mul hα hD1 h0 (by positivity)
    have h2 : A / s * (U * s ^ 2 + 16 * q * U * K ^ q * ℓ) = A * U * s + 16 * q * U * K ^ q * A * (ℓ / s) := by
      field_simp
    have h3 : ℓ / s ≤ s := by rw [div_le_iff₀ hs0]; nlinarith
    have h4 : 16 * q * U * K ^ q * A * (ℓ / s) ≤ 16 * q * U * K ^ q * A * s :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  -- the kill part
  have hK1 : (H : ℝ) * ((2 * M * (C₁ * ℓ ^ (q - 2) + ℓ ^ (q - 2) * s) + ((q : ℝ) - 1) * P * s) / N)
      ≤ (2 * U * K * (C₁ + 1) + ((q : ℝ) - 1) * U * K ^ (q - 1)) * s := by
    have hl : ℓ * ℓ ^ (q - 2) = L := by rw [hL, ← pow_succ', show q - 2 + 1 = q - 1 by omega]
    have e : (H : ℝ) * ((2 * M * (C₁ * ℓ ^ (q - 2) + ℓ ^ (q - 2) * s) + ((q : ℝ) - 1) * P * s) / N)
        = (2 * K * (C₁ + s) + ((q : ℝ) - 1) * K ^ (q - 1) * s) * X := by
      rw [hX, hPKL, hM, ← hl]; field_simp
    rw [e]
    have h1 : (2 * K * (C₁ + s) + ((q : ℝ) - 1) * K ^ (q - 1) * s) * X
        ≤ (2 * K * (C₁ + s) + ((q : ℝ) - 1) * K ^ (q - 1) * s) * U :=
      mul_le_mul_of_nonneg_left hXU (by have : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
                                        positivity)
    have h2 : C₁ + s ≤ (C₁ + 1) * s := by nlinarith
    have h3 : 2 * K * (C₁ + s) * U ≤ 2 * K * ((C₁ + 1) * s) * U := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * K * U)
      linarith
    nlinarith
  have e : (H : ℝ) * BcQ q N M (ℓ ^ (q - 2) * s) s (C₁ * ℓ ^ (q - 2)) H
      = alphaQ q N M s H 0 * ((H : ℝ) * ((M ^ 2 * (ℓ ^ (q - 2) * s) ^ 2 / P + 16 * q * (M * P)) / N))
        + (H : ℝ) * ((2 * M * (C₁ * ℓ ^ (q - 2) + ℓ ^ (q - 2) * s) + ((q : ℝ) - 1) * P * s) / N) := by
    unfold BcQ; ring
  rw [e]
  have hαA : alphaQ q N M s H 0 ≤ A := hα.trans (div_le_self hA0.le hs)
  have e2 : (A * U * (1 + 16 * q * K ^ q) + 2 * U * K * (C₁ + 1) + ((q : ℝ) - 1) * U * K ^ (q - 1)) * s
      = A * U * (1 + 16 * q * K ^ q) * s + (2 * U * K * (C₁ + 1) + ((q : ℝ) - 1) * U * K ^ (q - 1)) * s := by ring
  linarith

/-- **The excess has enough time.** With `G = n^{q-1}/ℓ^{q-1}`: if `2J ≤ n`, `J ≤ Kℓ`, `H > U·G - 1` and
`(2c+1)Kℓ^q ≤ (U - c)n`, then `n^q/(n-J)·c/ℓ^{q-1} + (J - 1) ≤ H`. -/
lemma time_boundQ {q : ℕ} (hq : 2 ≤ q) {n J ℓ c U K : ℝ} {H : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hc : 0 < c)
    (hJ0 : 0 ≤ J) (hJn : 2 * J ≤ n) (hJK : J ≤ K * ℓ) (hK : 0 ≤ K)
    (hH : U * (n ^ (q - 1) / ℓ ^ (q - 1)) < H + 1) (hev : (2 * c + 1) * K * ℓ ^ q ≤ (U - c) * n) :
    n ^ q / (n - J) * (c / ℓ ^ (q - 1)) + (J - 1) ≤ H := by
  have hq1 : 1 ≤ q := by omega
  have hn0 : 0 < n := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hnJ : 0 < n - J := by linarith
  set G := n ^ (q - 1) / ℓ ^ (q - 1) with hG
  have hG0 : 0 < G := by positivity
  have hnq : n ^ q = n ^ (q - 1) * n := by rw [← pow_succ, Nat.sub_add_cancel hq1]
  -- `n^q/(n-J) ≤ n^{q-1}(n + 2J)/n`
  have h1 : n ^ q / (n - J) ≤ n ^ (q - 1) * (1 + 2 * J / n) := by
    rw [div_le_iff₀ hnJ, hnq]
    have : n ≤ (1 + 2 * J / n) * (n - J) := by
      have e : (1 + 2 * J / n) * (n - J) = n + J - 2 * J * J / n := by field_simp; ring
      rw [e]
      have : 2 * J * J / n ≤ J := by rw [div_le_iff₀ hn0]; nlinarith
      linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ n ^ (q - 1))
    linarith
  have h2 : n ^ q / (n - J) * (c / ℓ ^ (q - 1)) ≤ c * G + 2 * c * J * (G / n) := by
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ c / ℓ ^ (q - 1))
    have e : n ^ (q - 1) * (1 + 2 * J / n) * (c / ℓ ^ (q - 1)) = c * G + 2 * c * J * (G / n) := by
      rw [hG]; field_simp
    linarith
  -- `G/n ≥ 1/ℓ^{q-1}`, so `J ≤ Kℓ^q·G/n`
  have hGn : 1 / ℓ ^ (q - 1) ≤ G / n := by
    rw [hG, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : n ≤ n ^ (q - 1) := le_self_pow₀ hn (by omega)
    nlinarith [pow_pos hℓ0 (q - 1)]
  have hℓq : ℓ ^ q = ℓ * ℓ ^ (q - 1) := by rw [← pow_succ', Nat.sub_add_cancel hq1]
  have hJ1 : J ≤ K * ℓ ^ q * (G / n) := by
    have : K * ℓ ^ q * (1 / ℓ ^ (q - 1)) = K * ℓ := by rw [hℓq]; field_simp
    have := mul_le_mul_of_nonneg_left hGn (by positivity : (0 : ℝ) ≤ K * ℓ ^ q)
    linarith
  have hJ2 : 2 * c * J * (G / n) ≤ 2 * c * (K * ℓ ^ q) * (G / n) := by
    have : J ≤ K * ℓ ^ q := by
      have : ℓ ≤ ℓ ^ q := le_self_pow₀ hℓ (by omega)
      nlinarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * c)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h3 : (2 * c + 1) * K * ℓ ^ q * (G / n) ≤ (U - c) * G := by
    have := mul_le_mul_of_nonneg_right hev (by positivity : (0 : ℝ) ≤ G / n)
    have e : (U - c) * n * (G / n) = (U - c) * G := by field_simp
    linarith
  have e : U * G = c * G + (U - c) * G := by ring
  nlinarith

/-- **The error terms.** If `H·ℓ^{q-1} ≤ U·N`, `n ≤ N = n^{q-1}` and `M = Kℓ`, then
`H·(8M²P²/N² + n((M/n)^q)²) ≤ 9UK^{2q}ℓ^{q+1}/n`. -/
lemma error_boundQ {q : ℕ} (hq : 2 ≤ q) {n ℓ K U : ℝ} {H : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K)
    (hU : 0 ≤ U) (hH : (H : ℝ) * ℓ ^ (q - 1) ≤ U * n ^ (q - 1)) :
    (H : ℝ) * (8 * (K * ℓ) ^ 2 * ((K * ℓ) ^ (q - 1)) ^ 2 / (n ^ (q - 1)) ^ 2 + n * ((K * ℓ / n) ^ q) ^ 2)
      ≤ 9 * U * K ^ (2 * q) * ℓ ^ (q + 1) / n := by
  have hq1 : 1 ≤ q := by omega
  have hn0 : 0 < n := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  set N := n ^ (q - 1) with hN
  have hN0 : 0 < N := by positivity
  have hnN : n ≤ N := le_self_pow₀ hn (by omega)
  set L := ℓ ^ (q - 1) with hL
  have hL0 : 0 < L := by positivity
  have hHU : (H : ℝ) ≤ U * N / L := by rw [le_div_iff₀ hL0]; exact hH
  have hp : (K * ℓ) ^ 2 * ((K * ℓ) ^ (q - 1)) ^ 2 = K ^ (2 * q) * ℓ ^ (q + 1) * L := by
    rw [hL, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have e1 : K ^ 2 * K ^ ((q - 1) * 2) = K ^ (2 * q) := by rw [← pow_add]; congr 1; omega
    have e2 : ℓ ^ 2 * ℓ ^ ((q - 1) * 2) = ℓ ^ (q + 1) * ℓ ^ (q - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc K ^ 2 * ℓ ^ 2 * (K ^ ((q - 1) * 2) * ℓ ^ ((q - 1) * 2))
        = (K ^ 2 * K ^ ((q - 1) * 2)) * (ℓ ^ 2 * ℓ ^ ((q - 1) * 2)) := by ring
      _ = _ := by rw [e1, e2]; ring
  set V := K ^ (2 * q) * ℓ ^ (q + 1) with hV
  have hV0 : 0 ≤ V := by positivity
  -- the second term
  have hq2 : n * ((K * ℓ / n) ^ q) ^ 2 = V * L / (n * N * N) := by
    have hnq : n ^ q = N * n := by rw [hN, ← pow_succ, Nat.sub_add_cancel hq1]
    have : ((K * ℓ) ^ q) ^ 2 = V * L := by
      rw [← hp]
      rw [← pow_mul, show q * 2 = 2 + (q - 1) * 2 by omega, pow_add, pow_mul]
    rw [div_pow, div_pow, this, hnq]
    field_simp
  have h1 : (H : ℝ) * (8 * (V * L) / N ^ 2 + V * L / (n * N * N)) ≤ U * N / L * (9 * (V * L) / (n * N)) := by
    apply mul_le_mul hHU _ (by positivity) (by positivity)
    have a1 : 8 * (V * L) / N ^ 2 ≤ 8 * (V * L) / (n * N) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [sq]; exact mul_le_mul_of_nonneg_right hnN hN0.le
    have a2 : V * L / (n * N * N) ≤ V * L / (n * N) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have : (1 : ℝ) ≤ N := hn.trans hnN
      nlinarith [mul_pos hn0 hN0]
    have e : 8 * (V * L) / (n * N) + V * L / (n * N) = 9 * (V * L) / (n * N) := by ring
    linarith
  rw [show 8 * (K * ℓ) ^ 2 * ((K * ℓ) ^ (q - 1)) ^ 2 = 8 * ((K * ℓ) ^ 2 * ((K * ℓ) ^ (q - 1)) ^ 2) by ring,
    hp, hq2]
  have e : U * N / L * (9 * (V * L) / (n * N)) = 9 * U * V / n := by field_simp
  rw [e] at h1
  have e2 : 9 * U * K ^ (2 * q) * ℓ ^ (q + 1) / n = 9 * U * V / n := by rw [hV]; ring
  linarith

end ReportFacts.TiltQ

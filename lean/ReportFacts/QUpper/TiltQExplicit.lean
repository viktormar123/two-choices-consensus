import ReportFacts.QUpper.TiltQStep

/-!
# Lemma `lem:tilt` at power `q`, explicit form for an abstract center path

`tilt_explicit_q` combines the one-round bound `tiltQ_step` with the comparison `le_hitQ`. It is stated for an
abstract center path: a real sequence `y_t` (the center of the chosen label at the integer times) and a
schedule `D_t` with, at every integer `t < H`,

* `0 ≤ y_t ≤ M` and `0 ≤ D_t ≤ M^{q-1}`, `D_t ≤ y_t^{q-1} + C₁`;
* the one-round error of the centers, `|y_{t+1} - y_t - y_t(y_t^{q-1} - D_t)/N| ≤ (3q+1)M^{2q-1}/N²` with
  `N = n^{q-1}` (the bound of `centersQ_step`).

Then the hitting probability of the chain with schedule `D_t + w` from `j₀ = y_0` is at least
`e^{-ψ₀}·excQ_H(1) - H·(η + ε)`, where `excQ_H(1)` is the probability that the excess alone reaches `J` within
`H` rounds, `ψ₀ = α₀ + H·Bc` is the Jensen price of the bulk, `η = 8M²P²/N²` bounds the per-round probability
that the bulk would go negative and `ε = n·((M/n)^q)²` the merge error of the split.
-/

open Real Set

namespace ReportFacts.TiltQ

open ReportFacts.Tilt (hsq)
open ReportFacts.QSample

variable {n q : ℕ} [NeZero n] [NeZero q]

omit [NeZero n] [NeZero q] in
/-- `avoidQ` uses the schedule only at times before `H`. -/
lemma avoidQ_congr {J H : ℕ} {d d' : ℕ → ℝ} (h : ∀ t < H, d t = d' t) :
    ∀ k ≤ H, avoidQ (n := n) (q := q) J H d k = avoidQ (n := n) (q := q) J H d' k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    funext j
    simp only [avoidQ]
    rw [ih (by omega), h _ (by omega)]

set_option maxHeartbeats 1000000 in
/-- **Lemma `lem:tilt` at power `q`, explicit form.** Let `q ≥ 2`, `1 ≤ M`, `1 ≤ w ≤ M^{q-1}`, `s > 0`,
`C₁ ≥ 0`, `J ≤ M`, `12qM^q ≤ n^{q-1}`, `3M² ≤ n` and `M^q ≤ n`. Let `y_t, D_t` be a center path on the
integer times `t < H` (see the module docstring) started at `y_0 = j₀ ∈ [1, J)`. Then the probability that the
chain with schedule `D_t + w` started at `j₀` reaches `J` within `H` rounds is at least
`e^{-(α₀ + H·Bc)}·excQ_H(1) - H·(8M²P²/N² + n((M/n)^q)²)` with `N = n^{q-1}` and `P = M^{q-1}`. -/
theorem tilt_explicit_q (hq : 2 ≤ q) {J H j₀ : ℕ} {yc Dt : ℕ → ℝ} {M w s C₁ : ℝ}
    (hM1 : 1 ≤ M) (hw : 1 ≤ w) (hwP : w ≤ M ^ (q - 1)) (hs : 0 < s) (hC₁ : 0 ≤ C₁)
    (hJM : (J : ℝ) ≤ M) (hnM : 12 * q * M ^ q ≤ (n : ℝ) ^ (q - 1)) (hnM2 : 3 * M ^ 2 ≤ n)
    (hnMq : M ^ q ≤ n) (hstart : yc 0 = j₀) (hj₁ : 1 ≤ j₀) (hjJ : j₀ < J)
    (hy : ∀ t < H, 0 ≤ yc t ∧ yc t ≤ M) (hD : ∀ t < H, 0 ≤ Dt t ∧ Dt t ≤ M ^ (q - 1))
    (hDy : ∀ t < H, Dt t ≤ yc t ^ (q - 1) + C₁)
    (hstep : ∀ t < H, |yc (t + 1) - yc t - yc t * (yc t ^ (q - 1) - Dt t) / (n : ℝ) ^ (q - 1)|
      ≤ (3 * q + 1) * M ^ (2 * q - 1) / ((n : ℝ) ^ (q - 1)) ^ 2) :
    exp (-(alphaQ q ((n : ℝ) ^ (q - 1)) M s H 0 + H * BcQ q ((n : ℝ) ^ (q - 1)) M w s C₁ H)) * excQ q n J H 1
        - H * (8 * M ^ 2 * (M ^ (q - 1)) ^ 2 / ((n : ℝ) ^ (q - 1)) ^ 2 + n * ((M / n) ^ q) ^ 2)
      ≤ 1 - avoidQ (n := n) (q := q) J H (fun t => Dt t + w) H j₀ := by
  have hn : (0 : ℝ) < n := ReportFacts.Tilt.n_pos
  have hq1 : 1 ≤ q := by omega
  set N := (n : ℝ) ^ (q - 1) with hNdef
  set P := M ^ (q - 1) with hPdef
  have hN : 0 < N := by positivity
  have hM0 : 0 ≤ M := by linarith
  have hP1 : 1 ≤ P := one_le_pow₀ hM1
  have hMq : M ^ q = M * P := by rw [hPdef, ← pow_succ', Nat.sub_add_cancel hq1]
  have hMP : P ≤ M * P := le_mul_of_one_le_left (by linarith) hM1
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h4P : 4 * P ≤ N := by
    have : 4 * P ≤ 12 * q * (M * P) := by nlinarith
    rw [← hMq] at this; linarith
  have hJ1 : 1 ≤ J := by omega
  have hJ1r : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hMMq : M ≤ M ^ q := le_self_pow₀ hM1 (by omega)
  have hJn : J ≤ n := by
    have : (J : ℝ) ≤ n := by linarith
    exact_mod_cast this
  -- the schedule, extended by `0` after `H`
  set Dt' : ℕ → ℝ := fun t => if t < H then Dt t else 0 with hDtdef
  have hDtH : ∀ t, t < H → Dt' t = Dt t := fun t ht => by simp only [hDtdef, if_pos ht]
  have hDt : ∀ t, 0 ≤ Dt' t ∧ Dt' t ≤ P := by
    intro t
    by_cases ht : t < H
    · rw [hDtH t ht]; exact hD t ht
    · simp only [hDtdef, if_neg ht]; exact ⟨le_rfl, by linarith⟩
  have hd2 : ∀ t, 2 * (Dt' t + w) ≤ N := fun t => by linarith [(hDt t).2]
  have hA : ∀ t, AdmissibleQ n q J (Dt' t + w) := by
    intro t
    have h1 := (hDt t).1
    refine ⟨by linarith [(hDt t).2], ?_, hJn⟩
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) - 1 := by linarith
    have hJM' : (J : ℝ) - 1 ≤ M := by linarith
    have : ((J : ℝ) - 1) ^ q ≤ M ^ q := pow_le_pow_left₀ hJ0 hJM' q
    have : (n : ℝ) ≤ n * (Dt' t + w) := le_mul_of_one_le_right hn.le (by linarith)
    linarith
  -- the error terms
  have hη : ∀ t, ∀ b e : ℕ, b + e < J →
      (b * lvQ n q (Dt' t + w) (b + e) + e * lvcQ n q (Dt' t + w) b e) ^ 2 / 2 ≤ 8 * M ^ 2 * P ^ 2 / N ^ 2 := by
    intro t b e hj
    obtain ⟨a0, _⟩ := lvQ_mem (hA t) hj
    obtain ⟨c0, _⟩ := lvcQ_mem (hA t) (hd2 t) hj
    obtain ⟨k0, k1⟩ := keepQ_mem (q := q) (b := b) (by linarith [(hDt t).1] : 0 ≤ Dt' t + w)
    have hs' := svQ_pos (hA t) (hd2 t) hj
    have hlv : lvQ n q (Dt' t + w) (b + e) ≤ 2 * P / N := by
      unfold lvQ
      have : (Dt' t + w) / N ≤ 2 * P / N := div_le_div_of_nonneg_right (by linarith [(hDt t).2]) hN.le
      have : 0 ≤ (((b + e : ℕ) : ℝ) / n) ^ q := by positivity
      linarith
    have hP12 : 2 * P / N ≤ 1 / 2 := by rw [div_le_iff₀ hN]; linarith
    have hsv : 1 / 2 ≤ svQ n q (Dt' t + w) b e := by unfold svQ; nlinarith
    have hlvc : lvcQ n q (Dt' t + w) b e ≤ 2 * lvQ n q (Dt' t + w) (b + e) := by
      unfold lvcQ
      rw [div_le_iff₀ hs']
      nlinarith
    have hbe : ((b : ℝ) + e) ≤ M := by
      have : ((b + e : ℕ) : ℝ) ≤ J := by exact_mod_cast hj.le
      push_cast at this; linarith
    have hS0 : 0 ≤ b * lvQ n q (Dt' t + w) (b + e) + e * lvcQ n q (Dt' t + w) b e := by positivity
    have hS : b * lvQ n q (Dt' t + w) (b + e) + e * lvcQ n q (Dt' t + w) b e ≤ 4 * M * P / N := by
      have h24 : 2 * P / N ≤ 4 * P / N := div_le_div_of_nonneg_right (by linarith) hN.le
      have h44 : 2 * (2 * P / N) = 4 * P / N := by ring
      have h1 : (b : ℝ) * lvQ n q (Dt' t + w) (b + e) ≤ b * (4 * P / N) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have h2 : (e : ℝ) * lvcQ n q (Dt' t + w) b e ≤ e * (4 * P / N) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have h3 : ((b : ℝ) + e) * (4 * P / N) ≤ M * (4 * P / N) :=
        mul_le_mul_of_nonneg_right hbe (by positivity)
      have h4 : M * (4 * P / N) = 4 * M * P / N := by ring
      linarith
    have := pow_le_pow_left₀ hS0 hS 2
    have h5 : (4 * M * P / N) ^ 2 / 2 = 8 * M ^ 2 * P ^ 2 / N ^ 2 := by field_simp; ring
    linarith
  have hε : ∀ b e : ℕ, b + e < J → ((n - J : ℕ) : ℝ) * (pEQ n q e * pBQ n q b e) ≤ n * ((M / n) ^ q) ^ 2 := by
    intro b e hj
    have hbe : (((b + e : ℕ) : ℝ) / n) ^ q ≤ (M / n) ^ q := by
      have : ((b + e : ℕ) : ℝ) ≤ M := by
        have : ((b + e : ℕ) : ℝ) ≤ J := by exact_mod_cast hj.le
        linarith
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right this hn.le) q
    have hE0 : 0 ≤ pEQ n q e := by unfold pEQ; positivity
    have hB0 : 0 ≤ pBQ n q b e := pBQ_nonneg
    have hsum := pEQ_add_pBQ (n := n) (q := q) (b := b) (e := e)
    have hE : pEQ n q e ≤ (M / n) ^ q := by linarith
    have hB : pBQ n q b e ≤ (M / n) ^ q := by linarith
    have hEB : pEQ n q e * pBQ n q b e ≤ ((M / n) ^ q) ^ 2 := by
      rw [sq]; exact mul_le_mul hE hB hB0 (by positivity)
    have hnJ : ((n - J : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n J
    exact mul_le_mul hnJ hEB (by positivity) hn.le
  -- the subsolution
  set η := 8 * M ^ 2 * P ^ 2 / N ^ 2 with hηdef
  set g := gsubQ n q J M w s C₁ η H yc with hg
  have hw0 : 0 < w := by linarith
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hg1 : ∀ t b e, g t b e ≤ 1 := by
    intro t b e
    simp only [hg, gsubQ]
    have h1 : exp (-psiQ q N M w s C₁ H yc t b) ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (psiQ_nonneg hq1 hN hM0 hw0.le hs hC₁ H yc t b))
    obtain ⟨x0, x1⟩ := excQ_mem (q := q) hJn (H - t) e
    have h2 : exp (-psiQ q N M w s C₁ H yc t b) * excQ q n J (H - t) e ≤ 1 := mul_le_one₀ h1 x0 x1
    have h3 : 0 ≤ η * ((H - t : ℕ) : ℝ) := by positivity
    linarith
  have hgT : ∀ b e, g H b e ≤ if J ≤ b + e then 1 else 0 := by
    intro b e
    simp only [hg, gsubQ, Nat.sub_self, excQ, Nat.cast_zero, mul_zero, sub_zero]
    by_cases he : J ≤ e
    · rw [if_pos he, if_pos (by omega), mul_one, exp_le_one_iff, neg_nonpos]
      exact psiQ_nonneg hq1 hN hM0 hw0.le hs hC₁ H yc H b
    · rw [if_neg he, mul_zero]
      split_ifs <;> norm_num
  have hstepg : ∀ t < H, ∀ b e, b + e < J → g t b e ≤ splitQ n q J (Dt' t + w) (g (t + 1)) b e := by
    intro t ht b e hj
    obtain ⟨hy0, hyM⟩ := hy t ht
    obtain ⟨hD0, hDP⟩ := hD t ht
    exact tiltQ_step (n := n) (J := J) (Dt := Dt') hq ht hj hM1 hw0 hwP hs hC₁ hJM hJn hnM hnM2 hy0 hyM
      (by rw [hDtH t ht]; exact hD0) (by rw [hDtH t ht]; exact hDP) (by rw [hDtH t ht]; exact hDy t ht)
      (by rw [hDtH t ht]; exact hstep t ht) (hA t) (hd2 t) (hη t)
  have key := le_hitQ (n := n) (q := q) (J := J) (T := H) (d := fun t => Dt' t + w) hA hd2 g hg1 hgT
    hstepg (by positivity) hε H le_rfl (j₀ - 1) 1
  rw [Nat.sub_self, show j₀ - 1 + 1 = j₀ by omega] at key
  have hav : avoidQ (n := n) (q := q) J H (fun t => Dt' t + w) (H - 0) j₀
      = avoidQ (n := n) (q := q) J H (fun t => Dt t + w) H j₀ := by
    rw [Nat.sub_zero, avoidQ_congr (d' := fun t => Dt t + w) (fun t ht => by simp only [hDtH t ht]) H le_rfl]
  simp only [hitQ, hav] at key
  have hpsi : psiQ q N M w s C₁ H yc 0 ((j₀ - 1 : ℕ) : ℝ) = alphaQ q N M s H 0 + H * BcQ q N M w s C₁ H := by
    simp only [psiQ, hstart, Nat.sub_zero]
    rw [Nat.cast_sub hj₁, Nat.cast_one, show (j₀ : ℝ) - (j₀ - 1) = 1 by ring]
    simp [hsq]
  simp only [hg, gsubQ, Nat.sub_zero] at key
  rw [show psiQ q ((n : ℝ) ^ (q - 1)) M w s C₁ H yc 0 ((j₀ - 1 : ℕ) : ℝ)
    = alphaQ q N M s H 0 + H * BcQ q N M w s C₁ H from hpsi] at key
  linarith

end ReportFacts.TiltQ

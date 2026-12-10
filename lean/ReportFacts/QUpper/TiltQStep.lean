import ReportFacts.QUpper.TiltQBulk
import ReportFacts.QUpper.TiltQExcess

/-!
# Lemma `lem:tilt` at power `q`: the subsolution of the split chain

As in `TiltStep.lean`, the candidate is `g_t(b, e) = e^{-ψ_t(b)}·excQ_{H-t}(e) - η·(H - t)`, with the potential
`ψ_t(B) = α_t·h(y_t - B) + (H - t)·Bc`. Write `N = n^{q-1}` and `P = M^{q-1}`. The weight is
`α_t = s⁻¹·(1 + 2(2q+2)P/N)^{H-t}` and the constant drift is
`Bc = α₀·(M²w²/P + 16qMP)/N + (2M(C₁ + w) + (q-1)Ps)/N`, where `s > 0` is a free scale (the report's
Cauchy–Schwarz step). `tiltQ_step` shows that one round of `splitQ` does not lower `g`.
-/

open Real

namespace ReportFacts.TiltQ

open ReportFacts.Tilt (hsq hsq_nonneg B3 B4)
open ReportFacts.QSample

variable {n q J : ℕ} [NeZero n] [NeZero q]

omit [NeZero n] [NeZero q] in
/-- The split of a product `A(b')·G(e')` factors into a bulk part and an excess part. -/
lemma splitQ_prod (d : ℝ) (A G : ℕ → ℝ) (b e : ℕ) :
    splitQ n q J d (fun b' e' => A b' * G e') b e
      = (svQ n q d b e ^ e * B3 (List.replicate (n - J) (pBQ n q b e)) (List.replicate b (lvQ n q d (b + e)))
          (List.replicate e (lvcQ n q d b e)) (fun v x z => if x + z ≤ b + v then A (b + v - x - z) else 0))
        * bexp (List.replicate (n - J) (pEQ n q e)) (fun u => G (e + min 1 u)) := by
  unfold splitQ B4 B3
  have h : ∀ (u v x z : ℕ), (if x + z ≤ b + v then A (b + v - x - z) * G (e + min 1 u) else 0)
      = G (e + min 1 u) * (if x + z ≤ b + v then A (b + v - x - z) else 0) := by
    intro u v x z; split_ifs <;> ring
  simp only [h, bexp_mul_left]
  rw [mul_assoc]
  congr 1
  rw [← bexp_mul_left]
  congr 1; funext u; ring

omit [NeZero n] [NeZero q] in
/-- The excess part of one round is the recursion of `exc`. -/
lemma excess_roundQ {e k : ℕ} (he : e < J) :
    bexp (List.replicate (n - J) (pEQ n q e)) (fun u => excQ q n J k (e + min 1 u)) = excQ q n J (k + 1) e := by
  have := bexp_min_one (n - J) (pEQ n q e) (fun k' => excQ q n J k (e + k'))
  rw [this]
  simp only [excQ, if_neg (show ¬ J ≤ e by omega), rateQ, pEQ, add_zero]
  ring


/-- The weight of the potential: `α_t = s⁻¹·(1 + 2(2q+2)P/N)^{H-t}` with `P = M^{q-1}`. -/
noncomputable def alphaQ (q : ℕ) (N M s : ℝ) (H t : ℕ) : ℝ :=
  (1 / s) * (1 + 2 * ((2 * q + 2) * M ^ (q - 1) / N)) ^ (H - t)

/-- The constant drift of the potential per round. -/
noncomputable def BcQ (q : ℕ) (N M w s C₁ : ℝ) (H : ℕ) : ℝ :=
  alphaQ q N M s H 0 * ((M ^ 2 * w ^ 2 / M ^ (q - 1) + 16 * q * (M * M ^ (q - 1))) / N)
    + (2 * M * (C₁ + w) + ((q : ℝ) - 1) * M ^ (q - 1) * s) / N

/-- The potential `ψ_t(B) = α_t·h(y_t - B) + (H - t)·Bc`. -/
noncomputable def psiQ (q : ℕ) (N M w s C₁ : ℝ) (H : ℕ) (yc : ℕ → ℝ) (t : ℕ) (B : ℝ) : ℝ :=
  alphaQ q N M s H t * hsq (yc t - B) + ((H - t : ℕ) : ℝ) * BcQ q N M w s C₁ H

/-- The candidate subsolution. -/
noncomputable def gsubQ (n q J : ℕ) (M w s C₁ η : ℝ) (H : ℕ) (yc : ℕ → ℝ) (t b e : ℕ) : ℝ :=
  exp (-psiQ q ((n : ℝ) ^ (q - 1)) M w s C₁ H yc t b) * excQ q n J (H - t) e - η * ((H - t : ℕ) : ℝ)

section pot

variable {N M w s C₁ : ℝ}

omit [NeZero q] in
lemma alphaQ_pos (hN : 0 < N) (hM : 0 ≤ M) (hs : 0 < s) (H t : ℕ) : 0 < alphaQ q N M s H t := by
  unfold alphaQ; positivity

omit [NeZero q] in
lemma alphaQ_le (hN : 0 < N) (hM : 0 ≤ M) (hs : 0 < s) (H t : ℕ) : alphaQ q N M s H t ≤ alphaQ q N M s H 0 := by
  unfold alphaQ
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_right₀ (by have : 0 ≤ (2 * q + 2) * M ^ (q - 1) / N := by positivity
                              linarith) (by omega)

omit [NeZero q] in
lemma one_div_le_alphaQ (hN : 0 < N) (hM : 0 ≤ M) (hs : 0 < s) (H t : ℕ) : 1 / s ≤ alphaQ q N M s H t := by
  unfold alphaQ
  have : (1 : ℝ) ≤ (1 + 2 * ((2 * q + 2) * M ^ (q - 1) / N)) ^ (H - t) :=
    one_le_pow₀ (by have : 0 ≤ (2 * q + 2) * M ^ (q - 1) / N := by positivity
                    linarith)
  have h0 : 0 ≤ 1 / s := by positivity
  nlinarith

omit [NeZero q] in
lemma BcQ_nonneg (hq : 1 ≤ q) (hN : 0 < N) (hM : 0 ≤ M) (hw : 0 ≤ w) (hs : 0 < s) (hC₁ : 0 ≤ C₁) (H : ℕ) :
    0 ≤ BcQ q N M w s C₁ H := by
  have := alphaQ_pos (q := q) hN hM hs H 0
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  unfold BcQ; positivity

omit [NeZero q] in
lemma psiQ_nonneg (hq : 1 ≤ q) (hN : 0 < N) (hM : 0 ≤ M) (hw : 0 ≤ w) (hs : 0 < s) (hC₁ : 0 ≤ C₁) (H : ℕ)
    (yc : ℕ → ℝ) (t : ℕ) (B : ℝ) : 0 ≤ psiQ q N M w s C₁ H yc t B := by
  have := alphaQ_pos (q := q) hN hM hs H t
  have := BcQ_nonneg hq hN hM hw hs hC₁ H
  have := hsq_nonneg (yc t - B)
  unfold psiQ; positivity

end pot

omit [NeZero n] [NeZero q] in
lemma natpow_q (hq : 1 ≤ q) : (n : ℝ) ^ q = (n : ℝ) ^ (q - 1) * n := by
  rw [← pow_succ, Nat.sub_add_cancel hq]

set_option maxHeartbeats 1000000 in
/-- **One round does not lower the subsolution.** The hypotheses are those of `bulk_realQ` at time `t`: the
center `y_t ∈ [0,M]`, `D_t ∈ [0, M^{q-1}]` with `D_t ≤ y_t^{q-1} + C₁`, the one-round error of the centers,
`J ≤ M`, `12qM^q ≤ n^{q-1}` and `3M² ≤ n`, and `η` bounds the probability that the bulk would go negative. -/
theorem tiltQ_step (hq : 2 ≤ q) {M w s C₁ η : ℝ} {H t : ℕ} {yc Dt : ℕ → ℝ} (htH : t < H) {b e : ℕ}
    (hj : b + e < J) (hM1 : 1 ≤ M) (hw : 0 < w) (hwP : w ≤ M ^ (q - 1)) (hs : 0 < s) (hC₁ : 0 ≤ C₁)
    (hJM : (J : ℝ) ≤ M) (hJn : J ≤ n) (hnM : 12 * q * M ^ q ≤ (n : ℝ) ^ (q - 1)) (hnM2 : 3 * M ^ 2 ≤ n)
    (hy0 : 0 ≤ yc t) (hyM : yc t ≤ M) (hD0 : 0 ≤ Dt t) (hDP : Dt t ≤ M ^ (q - 1))
    (hDy : Dt t ≤ yc t ^ (q - 1) + C₁)
    (hy₁ : |yc (t + 1) - yc t - yc t * (yc t ^ (q - 1) - Dt t) / (n : ℝ) ^ (q - 1)|
      ≤ (3 * q + 1) * M ^ (2 * q - 1) / ((n : ℝ) ^ (q - 1)) ^ 2)
    (hA : AdmissibleQ n q J (Dt t + w)) (hd2 : 2 * (Dt t + w) ≤ (n : ℝ) ^ (q - 1))
    (hη : ∀ b e : ℕ, b + e < J →
      (b * lvQ n q (Dt t + w) (b + e) + e * lvcQ n q (Dt t + w) b e) ^ 2 / 2 ≤ η) :
    gsubQ n q J M w s C₁ η H yc t b e
      ≤ splitQ n q J (Dt t + w) (gsubQ n q J M w s C₁ η H yc (t + 1)) b e := by
  have hn : (0 : ℝ) < n := ReportFacts.Tilt.n_pos
  have hq1 : 1 ≤ q := by omega
  have hN : (0 : ℝ) < (n : ℝ) ^ (q - 1) := by positivity
  have hM0 : 0 ≤ M := by linarith
  set N := (n : ℝ) ^ (q - 1) with hNdef
  set d := Dt t + w with hd
  have hη0 : 0 ≤ η := le_trans (by positivity) (hη b e hj)
  have hsplit : splitQ n q J d (gsubQ n q J M w s C₁ η H yc (t + 1)) b e
      = splitQ n q J d (fun b' e' => exp (-psiQ q N M w s C₁ H yc (t + 1) b') * excQ q n J (H - (t + 1)) e') b e
        + (-(η * ((H - (t + 1) : ℕ) : ℝ))) * splitQ n q J d (fun _ _ => 1) b e := by
    rw [← splitQ_add_const]
    rfl
  obtain ⟨hm0, hm1⟩ := splitQ_one_mem (b := b) (e := e) hA hd2 hj
  have hc0 : 0 ≤ η * ((H - (t + 1) : ℕ) : ℝ) := by positivity
  rw [hsplit, splitQ_prod, excess_roundQ (by omega), show H - (t + 1) + 1 = H - t by omega]
  have hnq : (n : ℝ) ^ q = N * n := natpow_q hq1
  have hkey := bulk_realQ hq (n := (n : ℝ)) (N := N) (M := M) (w := w) (s := s) (C₁ := C₁) (y := yc t)
    (y₁ := yc (t + 1)) (D := Dt t) (B := b) (E := e) (m := ((n - J : ℕ) : ℝ)) (a := lvQ n q d (b + e))
    (pk := keepQ q d b) (sv := svQ n q d b e) (mU := ((n - J : ℕ) : ℝ) * pBQ n q b e)
    (mX := b * lvQ n q d (b + e)) (mZ := e * lvcQ n q d b e) (α := alphaQ q N M s H t)
    (α' := alphaQ q N M s H (t + 1))
    (β := ((H - t : ℕ) : ℝ) * BcQ q N M w s C₁ H) (β' := ((H - (t + 1) : ℕ) : ℝ) * BcQ q N M w s C₁ H)
    hn hN hM1 hw hwP hs (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by have : ((b + e : ℕ) : ℝ) ≤ J := by exact_mod_cast hj.le
        push_cast at this; linarith)
    hy0 hyM hD0 hDP hDy hC₁ hy₁
    (by rw [Nat.cast_sub hJn]; linarith) (by rw [Nat.cast_sub hJn]; linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])
    hnM hnM2 (by simp only [lvQ, hd]; push_cast; rw [div_pow, hnq])
    (lvQ_mem hA hj).1 rfl rfl
    (by simp only [pBQ]; rw [hnq]) rfl (by simp only [lvcQ])
    (alphaQ_pos hN hM0 hs H (t + 1)).le
    (by
      have hα1 := one_div_le_alphaQ (q := q) hN hM0 hs H (t + 1)
      unfold alphaQ
      rw [show H - t = (H - (t + 1)) + 1 by omega, pow_succ]
      set X := (1 + 2 * ((2 * q + 2) * M ^ (q - 1) / N)) ^ (H - (t + 1))
      set g := (2 * q + 2) * M ^ (q - 1) / N with hg
      have hα1' : 1 / s ≤ 1 / s * X := hα1
      have hg0 : 0 ≤ g := by positivity
      have hkz : ((q : ℝ) - 1) * M ^ (q - 1) / (s * N) ≤ 1 / s * g := by
        rw [hg, div_mul_div_comm, one_mul]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : 0 ≤ M ^ (q - 1) := by positivity
        nlinarith
      have := mul_le_mul_of_nonneg_right hα1' hg0
      nlinarith)
    (by
      have hα := alphaQ_le (q := q) hN hM0 hs H (t + 1)
      have hσ : 0 ≤ (M ^ 2 * w ^ 2 / M ^ (q - 1) + 16 * q * (M * M ^ (q - 1))) / N := by positivity
      have := mul_le_mul_of_nonneg_right hα hσ
      have e1 : ((H - t : ℕ) : ℝ) = ((H - (t + 1) : ℕ) : ℝ) + 1 := by
        rw [show H - t = (H - (t + 1)) + 1 by omega]; push_cast; ring
      rw [e1]; unfold BcQ; nlinarith)
  have hround := bulk_roundQ (n := n) (J := J) hq hA hd2 hj (alphaQ_pos hN hM0 hs H (t + 1)).le
    (mul_nonneg (Nat.cast_nonneg _) (BcQ_nonneg hq1 hN hM0 hw.le hs hC₁ H)) (y := yc t) (y₁ := yc (t + 1))
    (α := alphaQ q N M s H t) (β := ((H - t : ℕ) : ℝ) * BcQ q N M w s C₁ H) hkey
  have hround' : exp (-psiQ q N M w s C₁ H yc t b) - η
      ≤ svQ n q d b e ^ e * B3 (List.replicate (n - J) (pBQ n q b e)) (List.replicate b (lvQ n q d (b + e)))
          (List.replicate e (lvcQ n q d b e))
          (fun v x z => if x + z ≤ b + v then exp (-psiQ q N M w s C₁ H yc (t + 1) ((b + v - x - z : ℕ) : ℝ))
            else 0) := by
    have := hη b e hj
    unfold psiQ
    linarith
  obtain ⟨x0, x1⟩ := excQ_mem (q := q) (n := n) hJn (H - t) e
  unfold gsubQ
  have e2 : ((H - t : ℕ) : ℝ) = ((H - (t + 1) : ℕ) : ℝ) + 1 := by
    rw [show H - t = (H - (t + 1)) + 1 by omega]; push_cast; ring
  rw [e2]
  have h3 := mul_le_mul_of_nonneg_right hround' x0
  have h4 : (-(η * ((H - (t + 1) : ℕ) : ℝ))) * splitQ n q J d (fun _ _ => 1) b e
      ≥ -(η * ((H - (t + 1) : ℕ) : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hm1 hc0
    linarith
  have h5 : η * excQ q n J (H - t) e ≤ η := by
    have := mul_le_mul_of_nonneg_left x1 hη0
    linarith
  have h6 := sub_mul (exp (-psiQ q N M w s C₁ H yc t b)) η (excQ q n J (H - t) e)
  have h7 : η * (((H - (t + 1) : ℕ) : ℝ) + 1) = η * ((H - (t + 1) : ℕ) : ℝ) + η := by ring
  rw [h7]
  linarith only [h3, h4, h5, h6]

end ReportFacts.TiltQ

import ReportFacts.TiltBulk
import ReportFacts.TiltExcess

/-!
# Lemma `lem:tilt`: the subsolution of the split chain

The candidate is `g_t(b, e) = e^{-ψ_t(b)}·exc_{H-t}(e) - η·(H - t)`: the probability `exc` that the excess alone
reaches `J` in the remaining rounds, times the Jensen price `e^{-ψ}` of keeping the bulk and avoiding the
kill, minus the accumulated probability that the bulk would go negative. `tilt_step` shows that one round
of the split does not lower it (the hypothesis `hstep` of `le_hit`). This is the discrete-time form of
"conditional on the excess path, the bulk survives with probability at least `e^{-𝔼 𝓘}`" in the proof of
Lemma `lem:tilt`: the potential `ψ` does not depend on the excess, so the bound is uniform over excess paths,
as in the report.
-/

open Real

namespace ReportFacts.Tilt

open TwoChoices

variable {n J : ℕ} [NeZero n]

/-- The split of a product `A(b')·G(e')` factors into a bulk part and an excess part. -/
lemma split_prod (d : ℝ) (A G : ℕ → ℝ) (b e : ℕ) :
    split n J d (fun b' e' => A b' * G e') b e
      = (sv n d b e ^ e * B3 (List.replicate (n - J) (pB n b e)) (List.replicate b (lv n d (b + e)))
          (List.replicate e (lvc n d b e)) (fun v x z => if x + z ≤ b + v then A (b + v - x - z) else 0))
        * bexp (List.replicate (n - J) (pE n e)) (fun u => G (e + min 1 u)) := by
  unfold split B4 B3
  have h : ∀ (u v x z : ℕ), (if x + z ≤ b + v then A (b + v - x - z) * G (e + min 1 u) else 0)
      = G (e + min 1 u) * (if x + z ≤ b + v then A (b + v - x - z) else 0) := by
    intro u v x z; split_ifs <;> ring
  simp only [h, bexp_mul_left]
  rw [mul_assoc]
  congr 1
  rw [← bexp_mul_left]
  congr 1; funext u; ring

/-- The excess part of one round is the recursion of `exc`. -/
lemma excess_round {e k : ℕ} (he : e < J) :
    bexp (List.replicate (n - J) (pE n e)) (fun u => exc n J k (e + min 1 u)) = exc n J (k + 1) e := by
  have := bexp_min_one (n - J) (pE n e) (fun k' => exc n J k (e + k'))
  rw [this]
  simp only [exc, if_neg (show ¬ J ≤ e by omega), rate, pE, add_zero]
  ring

/-- The weight of the potential: `α_t = (3w)⁻¹·(1 + 12M/n)^{H-t}`. -/
noncomputable def alpha (n M w : ℝ) (H t : ℕ) : ℝ := (1 / (3 * w)) * (1 + 2 * (6 * M / n)) ^ (H - t)

/-- The constant drift of the potential per round. -/
noncomputable def Bc (n M w C₁ : ℝ) (H : ℕ) : ℝ :=
  alpha n M w H 0 * (M / n * (w ^ 2 + 31 * M)) + 2 * M / n * (C₁ + 2 * w)

/-- The potential `ψ_t(B) = α_t·h(y_t - B) + (H - t)·Bc`. -/
noncomputable def psi (n M w C₁ : ℝ) (H : ℕ) (yc : ℕ → ℝ) (t : ℕ) (B : ℝ) : ℝ :=
  alpha n M w H t * hsq (yc t - B) + ((H - t : ℕ) : ℝ) * Bc n M w C₁ H

/-- The candidate subsolution. -/
noncomputable def gsub (M w C₁ η : ℝ) (H : ℕ) (yc : ℕ → ℝ) (t b e : ℕ) : ℝ :=
  exp (-psi n M w C₁ H yc t b) * exc n J (H - t) e - η * ((H - t : ℕ) : ℝ)

lemma alpha_pos {M w : ℝ} (hn : (0 : ℝ) < n) (hM : 0 ≤ M) (hw : 0 < w) (H t : ℕ) : 0 < alpha n M w H t := by
  unfold alpha; positivity

lemma alpha_le {M w : ℝ} (hn : (0 : ℝ) < n) (hM : 0 ≤ M) (hw : 0 < w) (H t : ℕ) :
    alpha n M w H t ≤ alpha n M w H 0 := by
  unfold alpha
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_right₀ (by have : 0 ≤ 6 * M / n := by positivity
                              linarith) (by omega)

lemma Bc_nonneg {M w C₁ : ℝ} (hn : (0 : ℝ) < n) (hM : 0 ≤ M) (hw : 0 < w) (hC₁ : 0 ≤ C₁) (H : ℕ) :
    0 ≤ Bc n M w C₁ H := by
  have := alpha_pos hn hM hw H 0
  unfold Bc; positivity

lemma psi_nonneg {M w C₁ : ℝ} (hn : (0 : ℝ) < n) (hM : 0 ≤ M) (hw : 0 < w) (hC₁ : 0 ≤ C₁) (H : ℕ)
    (yc : ℕ → ℝ) (t : ℕ) (B : ℝ) : 0 ≤ psi n M w C₁ H yc t B := by
  have := alpha_pos hn hM hw H t
  have := Bc_nonneg hn hM hw hC₁ H
  have := hsq_nonneg (yc t - B)
  unfold psi; positivity

/-- **One round does not lower the subsolution.** The hypotheses are those of `bulk_real` at time `t`: the
center `y_t ∈ [0,M]`, `D̄_t ∈ [0,M]` with `D̄_t ≤ y_t + C₁` (the hypothesis of Lemma `lem:tilt`), the one-round
error of the centers (`centers_step`), `J ≤ M` and `100M³ ≤ n`, and `η` bounds the probability that the bulk
would go negative. -/
theorem tilt_step {M w C₁ η : ℝ} {H t : ℕ} {yc Dt : ℕ → ℝ} (htH : t < H) {b e : ℕ} (hj : b + e < J)
    (hM1 : 1 ≤ M) (hw : 1 ≤ w) (hwM : w ≤ M) (hC₁ : 0 ≤ C₁) (hJM : (J : ℝ) ≤ M) (hJn : J ≤ n)
    (hnM : 100 * M ^ 3 ≤ n) (hy0 : 0 ≤ yc t) (hyM : yc t ≤ M) (hD0 : 0 ≤ Dt t) (hDM : Dt t ≤ M)
    (hDy : Dt t ≤ yc t + C₁)
    (hy₁ : |yc (t + 1) - yc t - yc t * (yc t - Dt t) / n| ≤ 5 * M ^ 3 / (n : ℝ) ^ 2)
    (hA : Admissible n J (Dt t + w)) (hd2 : 2 * (Dt t + w) ≤ n)
    (hη : ∀ b e : ℕ, b + e < J → (b * lv n (Dt t + w) (b + e) + e * lvc n (Dt t + w) b e) ^ 2 / 2 ≤ η) :
    gsub (n := n) (J := J) M w C₁ η H yc t b e
      ≤ split n J (Dt t + w) (gsub (n := n) (J := J) M w C₁ η H yc (t + 1)) b e := by
  have hn : (0 : ℝ) < n := n_pos
  have hM0 : 0 ≤ M := by linarith
  have hw0 : 0 < w := by linarith
  set d := Dt t + w with hd
  have hη0 : 0 ≤ η := le_trans (by positivity) (hη b e hj)
  -- the split of the constant part
  have hsplit : split n J d (gsub (n := n) (J := J) M w C₁ η H yc (t + 1)) b e
      = split n J d (fun b' e' => exp (-psi n M w C₁ H yc (t + 1) b') * exc n J (H - (t + 1)) e') b e
        + (-(η * ((H - (t + 1) : ℕ) : ℝ))) * split n J d (fun _ _ => 1) b e := by
    rw [← split_add_const]
    rfl
  obtain ⟨hm0, hm1⟩ := split_one_mem (b := b) (e := e) hA hd2 hj
  have hc0 : 0 ≤ η * ((H - (t + 1) : ℕ) : ℝ) := by positivity
  -- the product part
  rw [hsplit, split_prod, excess_round (by omega), show H - (t + 1) + 1 = H - t by omega]
  -- the bulk part, by `bulk_round` and `bulk_real`
  have hkey := bulk_real (n := (n : ℝ)) (M := M) (w := w) (C₁ := C₁) (y := yc t) (y₁ := yc (t + 1))
    (D := Dt t) (B := b) (E := e) (m := ((n - J : ℕ) : ℝ)) (a := lv n d (b + e)) (pk := keep d b)
    (sv := sv n d b e) (mU := ((n - J : ℕ) : ℝ) * pB n b e) (mX := b * lv n d (b + e))
    (mZ := e * lvc n d b e) (α := alpha n M w H t) (α' := alpha n M w H (t + 1))
    (β := ((H - t : ℕ) : ℝ) * Bc n M w C₁ H) (β' := ((H - (t + 1) : ℕ) : ℝ) * Bc n M w C₁ H)
    hn hM1 hw hwM (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by have : ((b + e : ℕ) : ℝ) ≤ J := by exact_mod_cast hj.le
        push_cast at this; linarith)
    hy0 hyM hD0 hDM hDy hC₁ hy₁
    (by rw [Nat.cast_sub hJn]; linarith) (by rw [Nat.cast_sub hJn]; linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])
    hnM (by simp only [lv, hd]; push_cast; try ring) (lv_mem hA hj).1 rfl rfl
    (by simp only [pB]) rfl (by simp only [lvc]; try ring)
    (alpha_pos hn hM0 hw0 H (t + 1)).le
    (by
      unfold alpha
      rw [show H - t = (H - (t + 1)) + 1 by omega, pow_succ]
      have h1 : (1 : ℝ) ≤ (1 + 2 * (6 * M / n)) ^ (H - (t + 1)) :=
        one_le_pow₀ (by have : 0 ≤ 6 * M / n := by positivity
                        linarith)
      have e1 : 2 * M / (n * w) = 1 / (3 * w) * (6 * M / n) := by field_simp; ring
      rw [e1]
      have : 1 / (3 * w) * (6 * M / n) ≤ 1 / (3 * w) * (1 + 2 * (6 * M / n)) ^ (H - (t + 1)) * (6 * M / n) := by
        have h6 : 0 ≤ 6 * M / n := by positivity
        have h3 : 0 ≤ 1 / (3 * w) := by positivity
        calc 1 / (3 * w) * (6 * M / n) = 1 / (3 * w) * 1 * (6 * M / n) := by ring
          _ ≤ _ := by gcongr
      nlinarith)
    (by
      have hα := alpha_le hn hM0 hw0 H (t + 1)
      have hσ : 0 ≤ M / n * (w ^ 2 + 31 * M) := by positivity
      have := mul_le_mul_of_nonneg_right hα hσ
      have e1 : ((H - t : ℕ) : ℝ) = ((H - (t + 1) : ℕ) : ℝ) + 1 := by
        rw [show H - t = (H - (t + 1)) + 1 by omega]; push_cast; ring
      rw [e1]; unfold Bc; nlinarith)
  have hround := bulk_round (n := n) (J := J) hA hd2 hj (alpha_pos hn hM0 hw0 H (t + 1)).le
    (mul_nonneg (Nat.cast_nonneg _) (Bc_nonneg hn hM0 hw0 hC₁ H)) (y := yc t) (y₁ := yc (t + 1))
    (α := alpha n M w H t) (β := ((H - t : ℕ) : ℝ) * Bc n M w C₁ H) hkey
  have hround' : exp (-psi n M w C₁ H yc t b) - η
      ≤ sv n d b e ^ e * B3 (List.replicate (n - J) (pB n b e)) (List.replicate b (lv n d (b + e)))
          (List.replicate e (lvc n d b e))
          (fun v x z => if x + z ≤ b + v then exp (-psi n M w C₁ H yc (t + 1) ((b + v - x - z : ℕ) : ℝ)) else 0) := by
    have := hη b e hj
    unfold psi
    linarith
  obtain ⟨x0, x1⟩ := exc_mem (n := n) hJn (H - t) e
  unfold gsub
  have e2 : ((H - t : ℕ) : ℝ) = ((H - (t + 1) : ℕ) : ℝ) + 1 := by
    rw [show H - t = (H - (t + 1)) + 1 by omega]; push_cast; ring
  rw [e2]
  have h3 := mul_le_mul_of_nonneg_right hround' x0
  have h4 : (-(η * ((H - (t + 1) : ℕ) : ℝ))) * split n J d (fun _ _ => 1) b e ≥ -(η * ((H - (t + 1) : ℕ) : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hm1 hc0
    linarith
  have h5 : η * exc n J (H - t) e ≤ η := by
    have := mul_le_mul_of_nonneg_left x1 hη0
    linarith
  have h6 := sub_mul (exp (-psi n M w C₁ H yc t b)) η (exc n J (H - t) e)
  have h7 : η * (((H - (t + 1) : ℕ) : ℝ) + 1) = η * ((H - (t + 1) : ℕ) : ℝ) + η := by ring
  rw [h7]
  linarith only [h3, h4, h5, h6]

end ReportFacts.Tilt

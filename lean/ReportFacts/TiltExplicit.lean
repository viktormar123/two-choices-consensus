import ReportFacts.TiltStep
import ReportFacts.Centers

/-!
# Lemma `lem:tilt` in explicit form

`tilt_explicit` combines the one-round bound `tilt_step` with the comparison `le_hit`: along centers that
stay in `[0, L]`, the hitting probability of the real chain from `j₀ = y_{i₀}(0)` is at least
`e^{-ψ₀}·exc_H(1) - H·(η + ε)`, where `exc_H(1)` is the probability that the excess alone reaches `J` within
`H` rounds, `ψ₀ = α₀ + H·Bc` is the Jensen price of the bulk, and `η + ε` bounds the per-round probability
that the bulk would go negative plus the merge error of the split.
-/

open Real Set

namespace ReportFacts.Tilt

open TwoChoices

/-- `avoid` uses the schedule only at times before `H`. -/
lemma avoid_congr {n J H : ℕ} [NeZero n] {d d' : ℕ → ℝ} (h : ∀ t < H, d t = d' t) :
    ∀ k ≤ H, avoid (n := n) J H d k = avoid (n := n) J H d' k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    funext j
    simp only [avoid]
    rw [ih (by omega), h _ (by omega)]

/-- While all centers stay in `[0, L]` and the mass is `n`, the mean `D̄` is in `[0, L]`. -/
lemma dbar_mem {ι : Type*} [Fintype ι] {n H L : ℝ} {y : ι → ℝ → ℝ} (hy : Centers.IsCenters n H y)
    (hn : 0 < n) (h0 : ∀ i, 0 ≤ y i 0) (hmass : ∑ i, y i 0 = n) (hL : ∀ t ∈ Icc 0 H, ∀ i, y i t ≤ L)
    {t : ℝ} (ht : t ∈ Icc 0 H) : 0 ≤ Centers.Dbar n y t ∧ Centers.Dbar n y t ≤ L := by
  have hm := Centers.centers_mass hy hn.ne' hmass t ht
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) hn.le, ?_⟩
  rw [Centers.Dbar, div_le_iff₀ hn]
  calc ∑ j, y j t ^ 2 ≤ ∑ j, L * y j t := Finset.sum_le_sum fun j _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hL t ht j) (Centers.centers_nonneg hy j (h0 j) t ht)
    _ = L * n := by rw [← Finset.mul_sum, hm]

/-- **Lemma `lem:tilt`, explicit form.** Let `y` be centers on `[0, H]` with nonnegative start and mass `n`
that stay below `L`, let `1 ≤ w`, `J ≤ L`, `100(L + w)³ ≤ n`, and let the tracked center start at
`y_{i₀}(0) = j₀ ∈ [1, J)` with `D̄_t ≤ y_{i₀}(t) + C₁` at the integer times before `H`. Then the probability
that the chain with schedule `D̄_t + w` started at `j₀` reaches `J` within `H` rounds is at least
`e^{-(α₀ + H·Bc)}·exc_H(1) - H·(8M⁴/n² + M⁴/n³)` with `M = L + w`. -/
theorem tilt_explicit {n J H j₀ : ℕ} [NeZero n] {ι : Type*} [Fintype ι] {y : ι → ℝ → ℝ} {i₀ : ι}
    {L w C₁ : ℝ} (hy : Centers.IsCenters (n : ℝ) (H : ℝ) y) (h0 : ∀ i, 0 ≤ y i 0)
    (hmass : ∑ i, y i 0 = n) (hL : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, y i t ≤ L) (hw : 1 ≤ w) (hC₁ : 0 ≤ C₁)
    (hJL : (J : ℝ) ≤ L) (hnM : 100 * (L + w) ^ 3 ≤ n) (hstart : y i₀ 0 = j₀) (hj₁ : 1 ≤ j₀)
    (hjJ : j₀ < J) (hDy : ∀ t : ℕ, t < H → Centers.Dbar (n : ℝ) y t ≤ y i₀ t + C₁) :
    exp (-(alpha n (L + w) w H 0 + H * Bc n (L + w) w C₁ H)) * exc n J H 1
        - H * (8 * (L + w) ^ 4 / (n : ℝ) ^ 2 + (L + w) ^ 4 / (n : ℝ) ^ 3)
      ≤ 1 - avoid (n := n) J H (fun t => Centers.Dbar (n : ℝ) y t + w) H j₀ := by
  have hn : (0 : ℝ) < n := n_pos
  obtain ⟨M, hMdef⟩ : ∃ M, M = L + w := ⟨_, rfl⟩
  rw [← hMdef]
  have hJ1 : 1 ≤ J := by omega
  have hJ1r : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hL0 : 0 ≤ L := by linarith
  have hwM : w ≤ M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hLM : L ≤ M := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hw0 : 0 < w := by linarith
  have hM23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM1 (by norm_num)
  have hM13 : M ≤ M ^ 3 := by nlinarith
  have hnM' : 100 * M ^ 3 ≤ n := by rw [hMdef]; exact hnM
  have hMn : 100 * M ≤ n := by linarith
  have hJn : J ≤ n := by
    have : (J : ℝ) ≤ n := by linarith
    exact_mod_cast this
  -- the schedule, extended by `0` after `H`
  set Dt : ℕ → ℝ := fun t => if t < H then Centers.Dbar (n : ℝ) y t else 0 with hDtdef
  have hDtH : ∀ t, t < H → Dt t = Centers.Dbar (n : ℝ) y t := fun t ht => by simp only [hDtdef, if_pos ht]
  have hmemH : ∀ t : ℕ, t < H → (t : ℝ) ∈ Icc (0 : ℝ) H := fun t ht =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast ht.le⟩
  have hDt : ∀ t, 0 ≤ Dt t ∧ Dt t ≤ L := by
    intro t
    by_cases ht : t < H
    · rw [hDtH t ht]; exact dbar_mem hy hn h0 hmass hL (hmemH t ht)
    · simp only [hDtdef, if_neg ht]; exact ⟨le_rfl, hL0⟩
  have hd2 : ∀ t, 2 * (Dt t + w) ≤ n := fun t => by linarith [(hDt t).2]
  have hA : ∀ t, Admissible n J (Dt t + w) := by
    intro t
    have h1 := (hDt t).1
    refine ⟨by linarith [(hDt t).2], ?_, hJ1, hJn⟩
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) - 1 := by linarith
    have hJM : (J : ℝ) - 1 ≤ M := by linarith
    have : ((J : ℝ) - 1) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hJ0 hJM 2
    have : (n : ℝ) ≤ n * (Dt t + w) := le_mul_of_one_le_right hn.le (by linarith)
    linarith
  -- the error terms
  have hη : ∀ t, ∀ b e : ℕ, b + e < J →
      (b * lv n (Dt t + w) (b + e) + e * lvc n (Dt t + w) b e) ^ 2 / 2 ≤ 8 * M ^ 4 / (n : ℝ) ^ 2 := by
    intro t b e hj
    obtain ⟨a0, _⟩ := lv_mem (hA t) hj
    obtain ⟨c0, _⟩ := lvc_mem (hA t) (hd2 t) hj
    obtain ⟨k0, k1⟩ := keep_mem (b := b) (hA t)
    have hs := sv_pos (hA t) (hd2 t) hj
    have hhalf := lv_le_half (hA t) (hd2 t) (b + e)
    have hsv : 1 / 2 ≤ sv n (Dt t + w) b e := by unfold sv; nlinarith
    have hlv : lv n (Dt t + w) (b + e) ≤ 2 * M / n := by
      unfold lv
      have : (Dt t + w) / n ≤ 2 * M / n := div_le_div_of_nonneg_right (by linarith [(hDt t).2]) hn.le
      nlinarith [sq_nonneg (((b + e : ℕ) : ℝ) / n)]
    have hlvc : lvc n (Dt t + w) b e ≤ 2 * lv n (Dt t + w) (b + e) := by
      unfold lvc
      rw [div_le_iff₀ hs]
      nlinarith
    have hbe : ((b : ℝ) + e) ≤ M := by
      have : ((b + e : ℕ) : ℝ) ≤ J := by exact_mod_cast hj.le
      push_cast at this; linarith
    have hS0 : 0 ≤ b * lv n (Dt t + w) (b + e) + e * lvc n (Dt t + w) b e := by positivity
    have hS : b * lv n (Dt t + w) (b + e) + e * lvc n (Dt t + w) b e ≤ 4 * M ^ 2 / n := by
      have h24 : 2 * M / n ≤ 4 * M / n := div_le_div_of_nonneg_right (by linarith) hn.le
      have h44 : 2 * (2 * M / n) = 4 * M / n := by ring
      have h1 : (b : ℝ) * lv n (Dt t + w) (b + e) ≤ b * (4 * M / n) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have h2 : (e : ℝ) * lvc n (Dt t + w) b e ≤ e * (4 * M / n) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have h3 : ((b : ℝ) + e) * (4 * M / n) ≤ M * (4 * M / n) :=
        mul_le_mul_of_nonneg_right hbe (by positivity)
      have h4 : M * (4 * M / n) = 4 * M ^ 2 / n := by ring
      linarith
    have := pow_le_pow_left₀ hS0 hS 2
    have h5 : (4 * M ^ 2 / n) ^ 2 / 2 = 8 * M ^ 4 / (n : ℝ) ^ 2 := by field_simp; ring
    linarith
  have hε : ∀ b e : ℕ, b + e < J → ((n - J : ℕ) : ℝ) * (pE n e * pB n b e) ≤ M ^ 4 / (n : ℝ) ^ 3 := by
    intro b e hj
    have hbe : (((b + e : ℕ) : ℝ) / n) ^ 2 ≤ (M / n) ^ 2 := by
      have : ((b + e : ℕ) : ℝ) ≤ M := by
        have : ((b + e : ℕ) : ℝ) ≤ J := by exact_mod_cast hj.le
        linarith
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right this hn.le) 2
    have hE0 : 0 ≤ pE n e := by unfold pE; positivity
    have hB0 : 0 ≤ pB n b e := by unfold pB; positivity
    have hsum := pE_add_pB (n := n) (b := b) (e := e)
    have hE : pE n e ≤ (M / n) ^ 2 := by linarith
    have hB : pB n b e ≤ (M / n) ^ 2 := by linarith
    have hEB : pE n e * pB n b e ≤ (M / n) ^ 2 * (M / n) ^ 2 :=
      mul_le_mul hE hB hB0 (by positivity)
    have hnJ : ((n - J : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n J
    calc ((n - J : ℕ) : ℝ) * (pE n e * pB n b e) ≤ n * ((M / n) ^ 2 * (M / n) ^ 2) :=
          mul_le_mul hnJ hEB (by positivity) hn.le
      _ = M ^ 4 / (n : ℝ) ^ 3 := by field_simp
  -- the subsolution
  set yc : ℕ → ℝ := fun t => y i₀ t with hyc
  set g := gsub (n := n) (J := J) M w C₁ (8 * M ^ 4 / (n : ℝ) ^ 2) H yc with hg
  have hη0 : (0 : ℝ) ≤ 8 * M ^ 4 / (n : ℝ) ^ 2 := by positivity
  have hg1 : ∀ t b e, g t b e ≤ 1 := by
    intro t b e
    simp only [hg, gsub]
    have h1 : exp (-psi n M w C₁ H yc t b) ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (psi_nonneg hn hM0 hw0 hC₁ H yc t b))
    obtain ⟨x0, x1⟩ := exc_mem hJn (H - t) e
    have h2 : exp (-psi n M w C₁ H yc t b) * exc n J (H - t) e ≤ 1 :=
      mul_le_one₀ h1 x0 x1
    have h3 : 0 ≤ 8 * M ^ 4 / (n : ℝ) ^ 2 * ((H - t : ℕ) : ℝ) := by positivity
    linarith
  have hgT : ∀ b e, g H b e ≤ if J ≤ b + e then 1 else 0 := by
    intro b e
    simp only [hg, gsub, Nat.sub_self, exc, Nat.cast_zero, mul_zero, sub_zero]
    by_cases he : J ≤ e
    · rw [if_pos he, if_pos (by omega), mul_one, exp_le_one_iff, neg_nonpos]
      exact psi_nonneg hn hM0 hw0 hC₁ H yc H b
    · rw [if_neg he, mul_zero]
      split_ifs <;> norm_num
  have hstep : ∀ t < H, ∀ b e, b + e < J → g t b e ≤ split n J (Dt t + w) (g (t + 1)) b e := by
    intro t ht b e hj
    have htm := hmemH t ht
    have hD := hDt t
    rw [hDtH t ht] at hD
    have hsub : Icc (t : ℝ) (t + 1) ⊆ Icc (0 : ℝ) H :=
      Icc_subset_Icc (Nat.cast_nonneg _) (by exact_mod_cast ht)
    have hstepc := Centers.centers_step hy hn (t := t) (b := L) (Nat.cast_nonneg _)
      (by exact_mod_cast ht)
      (fun s hs j => ⟨Centers.centers_nonneg hy j (h0 j) s (hsub hs), hL s (hsub hs) j⟩)
      (fun s hs => Centers.centers_mass hy hn.ne' hmass s (hsub hs)) i₀
    have h5 : 5 * L ^ 3 / (n : ℝ) ^ 2 ≤ 5 * M ^ 3 / (n : ℝ) ^ 2 := by
      have : L ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hL0 hLM 3
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine tilt_step (n := n) (J := J) (Dt := Dt) ht hj hM1 hw hwM hC₁ (by linarith) hJn hnM'
      (Centers.centers_nonneg hy i₀ (h0 i₀) t htm) (by linarith [hL t htm i₀])
      (by rw [hDtH t ht]; exact hD.1) (by rw [hDtH t ht]; linarith [hD.2])
      (by rw [hDtH t ht]; exact hDy t ht) ?_ (hA t) (hd2 t) (hη t)
    simp only [hyc, hDtH t ht]
    push_cast
    exact hstepc.trans h5
  have key := le_hit (n := n) (J := J) (T := H) (d := fun t => Dt t + w) hA hd2 g hg1 hgT hstep
    (by positivity) hε H le_rfl (j₀ - 1) 1
  rw [Nat.sub_self, show j₀ - 1 + 1 = j₀ by omega] at key
  have hav : avoid (n := n) J H (fun t => Dt t + w) (H - 0) j₀
      = avoid (n := n) J H (fun t => Centers.Dbar (n : ℝ) y t + w) H j₀ := by
    rw [Nat.sub_zero, avoid_congr (d' := fun t => Centers.Dbar (n : ℝ) y t + w)
      (fun t ht => by simp only [hDtH t ht]) H le_rfl]
  simp only [hit, hav] at key
  have hpsi : psi n M w C₁ H yc 0 ((j₀ - 1 : ℕ) : ℝ) = alpha n M w H 0 + H * Bc n M w C₁ H := by
    simp only [psi, hyc, Nat.cast_zero, hstart, Nat.sub_zero]
    rw [Nat.cast_sub hj₁, Nat.cast_one, show (j₀ : ℝ) - (j₀ - 1) = 1 by ring]
    simp [hsq]
  simp only [hg, gsub, Nat.sub_zero, hpsi] at key
  linarith

end ReportFacts.Tilt

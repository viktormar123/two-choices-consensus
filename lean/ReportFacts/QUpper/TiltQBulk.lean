import ReportFacts.QUpper.TiltQSplit
import ReportFacts.QUpper.TiltQArith

/-!
# Lemma `lem:tilt` at power `q`: one round of the bulk, priced by Jensen

`bulk_roundQ` is `bulk_round` (`TiltBulk.lean`) for the split `splitQ`: if the potential
`ψ(B) = α·h(y - B) + β` decreases in mean over one round of the bulk and the kill (the inequality of
`bulk_realQ`), then one round keeps `e^{-ψ}` up to the probability `(ba + ea')²/2` that the bulk would go
negative. The proof is that of `bulk_round`: Jensen's inequality for `exp`, the mean and second moment of the
counts, and a penalty for a negative bulk.
-/

open Real

namespace ReportFacts.TiltQ

open ReportFacts.Tilt (hsq hsq_nonneg hsq_sub_le B3 B3_mono B3_add B3_mul_left B3_const B3_sub B3_jensen B3_v B3_x
  B3_z B3_sq B3_pen nat_sq_sub_nonneg sq_diff_le list_sum_rep)
open ReportFacts.QSample

variable {n q J : ℕ} [NeZero n] [NeZero q]

/-- **One round of the bulk, priced by Jensen's inequality.** If the potential decreases in mean
(`key`, the inequality of `bulk_real`), then one round of the split, restricted to the bulk and the kill, keeps
`e^{-ψ}` up to the probability `(ba + ea')²/2` that the bulk would go negative. -/
theorem bulk_roundQ (hq : 2 ≤ q) {d : ℝ} {b e : ℕ} (hA : AdmissibleQ n q J d) (hd2 : 2 * d ≤ (n : ℝ) ^ (q - 1))
    (hj : b + e < J)
    {α α' β β' y y₁ : ℝ} (hα' : 0 ≤ α') (hβ' : 0 ≤ β')
    (key : -e * log (svQ n q d b e) + α' * (hsq (y - b) - 2 * max (y - b) 0 * (((n - J : ℕ) : ℝ) * pBQ n q b e
        - b * lvQ n q d (b + e) - e * lvcQ n q d b e - (y₁ - y))
        + (2 * ((((n - J : ℕ) : ℝ) * pBQ n q b e + b * lvQ n q d (b + e) + e * lvcQ n q d b e) ^ 2
          + (((n - J : ℕ) : ℝ) * pBQ n q b e + b * lvQ n q d (b + e) + e * lvcQ n q d b e)) + 2 * (y₁ - y) ^ 2)) + β'
        ≤ α * hsq (y - b) + β) :
    exp (-(α * hsq (y - b) + β)) - (b * lvQ n q d (b + e) + e * lvcQ n q d b e) ^ 2 / 2
      ≤ svQ n q d b e ^ e * B3 (List.replicate (n - J) (pBQ n q b e)) (List.replicate b (lvQ n q d (b + e)))
          (List.replicate e (lvcQ n q d b e))
          (fun v x z => if x + z ≤ b + v then exp (-(α' * hsq (y₁ - ((b + v - x - z : ℕ) : ℝ)) + β')) else 0) := by
  obtain ⟨a0, a1⟩ := lvQ_mem hA hj
  obtain ⟨c0, c1⟩ := lvcQ_mem hA hd2 hj
  obtain ⟨b0, b1⟩ := pBQ_mem hA hj
  have hs := svQ_pos hA hd2 hj
  have hs1 := svQ_le_one hA hj
  set a := lvQ n q d (b + e)
  set a' := lvcQ n q d b e
  set m := n - J
  have hU := probs_replicate b0 b1 m
  have hX := probs_replicate a0 a1 b
  have hZ := probs_replicate c0 c1 e
  set lU := List.replicate m (pBQ n q b e)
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
          simp only [a', lvcQ, keepQ, hb, Nat.cast_zero, zero_pow (show q - 1 ≠ 0 by omega), mul_zero, zero_div,
            min_eq_right zero_le_one]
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
  have hΦmean : B3 lU lX lZ Φ ≤ α' * (hsq ζ - 2 * max ζ 0 * (((m : ℕ) : ℝ) * pBQ n q b e - b * a - e * a' - δ)
      + (2 * ((((m : ℕ) : ℝ) * pBQ n q b e + b * a + e * a') ^ 2 + (((m : ℕ) : ℝ) * pBQ n q b e + b * a + e * a'))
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
  have hexp : svQ n q d b e ^ e * exp (-B3 lU lX lZ Φ) ≥ exp (-(α * hsq ζ + β)) := by
    rw [← exp_log hs, ← exp_nat_mul, ← exp_add]
    apply exp_le_exp.2
    have : -(e : ℝ) * log (svQ n q d b e) + B3 lU lX lZ Φ ≤ α * hsq ζ + β := by
      linarith only [key, hΦmean]
    linarith only [this]
  have hsv0 : 0 ≤ svQ n q d b e ^ e := by positivity
  have hsv1 : svQ n q d b e ^ e ≤ 1 := pow_le_one₀ hs.le hs1
  have hP0 : 0 ≤ B3 lU lX lZ pen := by
    have := B3_mono hU hX hZ (f := fun _ _ _ => (0 : ℝ)) (g := pen) fun v x z hx hz => by
      simp only [pen]
      have : (0 : ℝ) ≤ ((x : ℝ) + z) ^ 2 - (x + z) := by
        have := nat_sq_sub_nonneg (x + z); push_cast at this; exact this
      have : (0 : ℝ) ≤ if b = 0 then (z : ℝ) else 0 := by split_ifs <;> positivity
      positivity
    rwa [B3_const] at this
  calc exp (-(α * hsq ζ + β)) - (b * a + e * a') ^ 2 / 2
      ≤ svQ n q d b e ^ e * exp (-B3 lU lX lZ Φ) - B3 lU lX lZ pen := by linarith only [hexp, hpen]
    _ ≤ svQ n q d b e ^ e * (B3 lU lX lZ (fun v x z => exp (-Φ v x z)) - B3 lU lX lZ pen) := by
        have h1 := mul_le_mul_of_nonneg_left hJ hsv0
        have h2 : svQ n q d b e ^ e * B3 lU lX lZ pen ≤ B3 lU lX lZ pen := by
          calc _ ≤ 1 * B3 lU lX lZ pen := mul_le_mul_of_nonneg_right hsv1 hP0
            _ = _ := one_mul _
        rw [mul_sub]
        linarith only [h1, h2]
    _ ≤ _ := mul_le_mul_of_nonneg_left hI hsv0

end ReportFacts.TiltQ

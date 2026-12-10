import ReportFacts.MainAux3

/-!
# The uniform upper bound of Theorem `thm:main`

`upper_uniform` is the proof "Uniform upper bound in Theorem `thm:main`" of Section `sec:casec`, with Theorem
`thm:completion` as the only hypothesis. Fix `ε > 0`, `V` from Lemma `lem:largefinish` for `ε/4`,
`U = π²/4 + ε/2`, `H = ⌊U·n/log n⌋` and `π²/(4U) < ρ < 1`.

* If the largest group has at least `V log n` holders, Lemma `lem:largefinish` finishes (`largefinish_uniform`).
* Otherwise take the centers from the initial sizes (`centers_exist_mem`).
  - If every center stays below `3V log n` on `[0,H]`: many trials (`trials_at`, with Lemmas `lem:tilt`,
    `lem:witness`, `lem:energy`).
  - If some center reaches `3V log n` by `H`: Lemma `lem:largecenter` (`largecenter_asymptotic`), at the integer
    time `H' ≤ H` of `first_hit`.
  In both sub-branches some group reaches `J = ⌈2V log n⌉ ≥ V log n` by `H`, and Lemma `lem:largefinish`,
  second claim (`largefinish_restart`), finishes within `⌊(ε/4)·n/log n⌋` more rounds.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.Main

open TwoChoices Centers

/-- `P·log^k n·n^{-a} ≤ n^{-c}/4` for all large `n`, when `c < a`. -/
lemma ev_small (P : ℝ) (k : ℕ) {a c : ℝ} (hca : c < a) :
    ∀ᶠ n : ℕ in atTop, P * log n ^ k * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-c) / 4 := by
  filter_upwards [Tilt.ev_log_pow (4 * P) k (sub_pos.2 hca), eventually_ge_atTop 1] with n h hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (n : ℝ) ^ (a - c) * (n : ℝ) ^ (-a) = (n : ℝ) ^ (-c) := by rw [← rpow_add hnR]; ring_nf
  have h0 : 0 ≤ (n : ℝ) ^ (-a) := (rpow_pos_of_pos hnR _).le
  calc P * log n ^ k * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (a - c) / 4 * (n : ℝ) ^ (-a) :=
        mul_le_mul_of_nonneg_right (by linarith) h0
    _ = (n : ℝ) ^ (-c) / 4 := by rw [div_mul_eq_mul_div, e]

lemma pi_sq_div_four_gt_one : 1 < π ^ 2 / 4 := by
  have := pi_gt_three
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **The uniform upper bound in Theorem `thm:main`.** Assume Theorem `thm:completion`. For every `ε > 0` there are
`c > 0` and `n₀` such that for `n ≥ n₀` and every start, the probability that no consensus occurs at any time
`k ≤ (π²/4 + ε)·n/log n` is at most `n^{-c}`. -/
theorem upper_uniform (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c₀ : Config n,
      (chain n c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ (π ^ 2 / 4 + ε) * n / log n → ¬ consensus n (ω k)}
        ≤ (n : ℝ) ^ (-c) := by
  obtain ⟨V, hV1, nLF, hLF⟩ := largefinish_uniform hcomp (ε := ε / 4) (by positivity)
  set U := π ^ 2 / 4 + ε / 2 with hUdef
  have hU : π ^ 2 / 4 < U := by linarith
  have hU1 : 1 ≤ U := by linarith [pi_sq_div_four_gt_one]
  have hU0 : 0 < U := by linarith
  have hq : π ^ 2 / (4 * U) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  set ρ := (π ^ 2 / (4 * U) + 1) / 2 with hρdef
  have hρ : π ^ 2 / (4 * U) < ρ := by rw [hρdef]; linarith
  have hρ1 : ρ < 1 := by rw [hρdef]; linarith
  set K := 3 * V + 1
  have hK : 1 ≤ K := by linarith
  set C₁ := 3 * V * exp (3 * V * U)
  have hC₁ : 0 ≤ C₁ := by positivity
  obtain ⟨nT, hT⟩ := Tilt.tilt (C₁ := C₁) hK hC₁ hU hρ
  obtain ⟨nTr, hTr⟩ := tracking_asymptotic K U hK hU1
  obtain ⟨nLC, hLC⟩ := largecenter_asymptotic V U hV1 hU1
  set κ := (V / (4 * exp (2 * (3 * V + 2) * U))) ^ 2
    / (2 * (2 * U * (3 * V + 2) ^ 2 + V / (4 * exp (2 * (3 * V + 2) * U)) / 3)) with hκdef
  have hκ : 0 < κ := by rw [hκdef]; positivity
  set c := min aLF (min κ 1) / 2 with hcdef
  have hc : 0 < c := by have := aLF_pos; rw [hcdef]; positivity
  have hca : c < aLF := by
    have := min_le_left aLF (min κ 1); have := aLF_pos; rw [hcdef]; linarith
  have hcκ : c < κ := by
    have := min_le_left κ 1; have := min_le_right aLF (min κ 1)
    have : 0 < min aLF (min κ 1) := by have := aLF_pos; positivity
    rw [hcdef]; linarith
  have hc1 : c < 1 := by
    have := min_le_right κ 1; have := min_le_right aLF (min κ 1)
    have : 0 < min aLF (min κ 1) := by have := aLF_pos; positivity
    rw [hcdef]; linarith
  have ev : ∀ᶠ n : ℕ in atTop, nLF ≤ n ∧ nT ≤ n ∧ nTr ≤ n ∧ nLC ≤ n ∧ 1 ≤ log n ∧
      (3 * V + 1) * log n ^ 1 ≤ (n : ℝ) ^ (1 : ℝ) ∧
      (4 * V ^ 2 + 2 * V + 1) * log n ^ 2 ≤ (n : ℝ) ^ (1 : ℝ) ∧
      9 * V ^ 2 * log n ^ 2 ≤ (n : ℝ) ^ (1 : ℝ) ∧
      V * log n ^ 3 ≤ (n : ℝ) ^ (1 - ρ) ∧
      1 * log n ^ 0 * (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-c) / 4 ∧
      16 * U * (K + 2) ^ 3 * log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-c) / 4 ∧
      16 * U * (3 * V + 2) ^ 3 * log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-c) / 4 ∧
      2 * log n ^ 0 * (n : ℝ) ^ (-κ) ≤ (n : ℝ) ^ (-c) / 4 ∧
      1 * log n ^ 0 * (n : ℝ) ^ (-aLF) ≤ (n : ℝ) ^ (-c) / 4 :=
    (eventually_ge_atTop nLF).and <| (eventually_ge_atTop nT).and <| (eventually_ge_atTop nTr).and <|
      (eventually_ge_atTop nLC).and <| (Tilt.ev_le_log 1).and <|
      (Tilt.ev_log_pow _ 1 one_pos).and <| (Tilt.ev_log_pow _ 2 one_pos).and <|
      (Tilt.ev_log_pow _ 2 one_pos).and <| (Tilt.ev_log_pow _ 3 (by linarith)).and <|
      (ev_small 1 0 hc1).and <| (ev_small _ 2 hc1).and <| (ev_small _ 2 hc1).and <|
      (ev_small 2 0 hcκ).and (ev_small 1 0 hca)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨c, hc, n₀, fun n hn _ c₀ => ?_⟩
  obtain ⟨hnLF, hnT, hnTr, hnLC, hℓ, e1, e2, e3, e4, s1, s2, s3, s4, s5⟩ := hn₀ n hn
  simp only [pow_one, rpow_one, pow_zero, mul_one, one_mul] at e1 e2 e3 s1 s4 s5
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set ℓ := log (n : ℝ)
  have hℓ0 : 0 < ℓ := by linarith
  have hpc : 0 < (n : ℝ) ^ (-c) := rpow_pos_of_pos hnR _
  have hinv : (n : ℝ) ^ (-(1 : ℝ)) = 1 / n := by rw [rpow_neg_one, one_div]
  rw [hinv] at s1 s2 s3
  set h := ⌊ε / 4 * n / ℓ⌋₊
  have hhle : (h : ℝ) ≤ ε / 4 * n / ℓ := Nat.floor_le (by positivity)
  -- Case 1: a large group.
  by_cases hbig : ∃ i, V * ℓ ≤ size n i c₀
  · refine le_trans (measureReal_mono ?_) ((hLF n hnLF c₀ hbig).trans (by linarith))
    intro ω hω k hk
    refine hω k ((Nat.cast_le.2 hk).trans (hhle.trans ?_))
    rw [div_le_div_iff_of_pos_right hℓ0]
    have : 0 ≤ π ^ 2 / 4 := by positivity
    nlinarith
  push Not at hbig
  -- Case 2: all groups below `V log n`. Restart Lemma `lem:largefinish` at the hit of `J`.
  set H := ⌊U * n / ℓ⌋₊
  have hHle : (H : ℝ) ≤ U * n / ℓ := Nat.floor_le (by positivity)
  set J := ⌈2 * V * ℓ⌉₊
  have hJ1 : V * ℓ ≤ J := le_trans (by nlinarith) (Nat.le_ceil _)
  have hJ2 : (J : ℝ) ≤ 2 * V * ℓ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hrestart : ∀ H₀ : ℕ, H₀ ≤ H → ∀ B : ℝ,
      (chain n c₀).real {ω | ∀ t ≤ H₀, ∀ i, size n i (ω t) < J} ≤ B →
      (chain n c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ (π ^ 2 / 4 + ε) * n / ℓ → ¬ consensus n (ω k)}
        ≤ B + (n : ℝ) ^ (-aLF) := by
    intro H₀ hH₀ B hB
    have hr := largefinish_restart n c₀ hJ1 H₀ h (rpow_pos_of_pos hnR _).le
      (fun c hc => hLF n hnLF c hc)
    refine le_trans (measureReal_mono ?_) (hr.trans (add_le_add hB le_rfl))
    intro ω hω k hk
    refine hω k ?_
    have h1 : (k : ℝ) ≤ H₀ + h := by exact_mod_cast hk
    have h2 : (H₀ : ℝ) ≤ H := by exact_mod_cast hH₀
    have h3 : (H₀ : ℝ) + h ≤ (π ^ 2 / 4 + ε) * n / ℓ := by
      have e : (π ^ 2 / 4 + ε) * n / ℓ = U * n / ℓ + ε / 4 * n / ℓ + ε / 4 * n / ℓ := by
        rw [hUdef]; ring
      have : 0 ≤ ε / 4 * n / ℓ := by positivity
      linarith
    linarith
  -- The centers.
  obtain ⟨y, hy, hy0, hmem⟩ := centers_exist_mem (ι := Fin n) hnR (H := (H : ℝ)) (Nat.cast_nonneg _)
    (fun i => (size n i c₀ : ℝ)) (fun i => Nat.cast_nonneg _) (sum_size n c₀)
  have hpos : ∀ i, 0 ≤ y i 0 := fun i => by rw [hy0]; exact Nat.cast_nonneg _
  have hmass0 : ∑ i, y i 0 = n := by simp_rw [hy0]; exact sum_size n c₀
  by_cases hall : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, y i t ≤ 3 * V * ℓ
  · -- Many trials.
    have hTat := fun (i₀ : Fin n) (j₀ : ℕ) (h0 : y i₀ 0 = j₀) (h1 : 1 ≤ j₀) (h2 : j₀ < J) hD =>
      hT n hnT y i₀ J j₀ hy hpos hmass0
        (fun t ht i => (hall t ht i).trans (by nlinarith)) (by nlinarith) h0 h1 h2 hD
    have hTr' := hTr n hnTr c₀ y H hHle hy hy0 (fun t ht i => (hall t ht i).trans (by nlinarith))
    have hbr := trials_at hV1 c₀ hℓ hbig hHle hJ1 hJ2 y hy hy0 hall hTat hTr' (by nlinarith)
      (by nlinarith) (by rwa [rpow_sub hnR, rpow_one, div_eq_mul_inv, ← rpow_neg hnR.le] at e4)
    refine (hrestart H le_rfl _ hbr).trans ?_
    have : 16 * U * (K + 2) ^ 3 * ℓ ^ 2 / n = 16 * U * (K + 2) ^ 3 * ℓ ^ 2 * (1 / n) := by ring
    linarith
  · -- A large center.
    push Not at hall
    obtain ⟨H', hH'1, hH'H, hH'b, i₀, hi₀⟩ := first_hit (Nat.pos_of_neZero n) y hy hpos hmass0
      (b := 3 * V * ℓ) (fun i => by rw [hy0]; nlinarith [hbig i]) (by nlinarith)
      (by obtain ⟨t, ht, i, hi⟩ := hall; exact ⟨t, ht, i, hi.le⟩)
    have hH'n : (H' : ℝ) ≤ U * n / ℓ := hH'H.trans hHle
    have hbr := hLC n hnLC c₀ y H' i₀ hH'1 hH'n (isCenters_mono hy hH'H) hy0 hH'b hi₀
    have hH'N : H' ≤ H := by exact_mod_cast hH'H
    refine (hrestart H' hH'N _ hbr).trans ?_
    have : 16 * U * (3 * V + 2) ^ 3 * ℓ ^ 2 / n = 16 * U * (3 * V + 2) ^ 3 * ℓ ^ 2 * (1 / n) := by ring
    linarith

end ReportFacts.Main

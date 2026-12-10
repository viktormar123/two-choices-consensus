import ReportFacts.MainAux2

/-!
# The branch "many trials" of the uniform upper bound in Theorem `thm:main`

`trials_at` is the first branch of the proof of the uniform upper bound (Section `sec:casec`), at one `n`:
every center stays below `3V log n` on `[0, H]`. The groups with at least `j₀` holders (Section `sec:trials`)
each start the chain of Lemma `lem:witness`, which reaches `J` with probability at least `n^{-ρ}` by Lemma
`lem:tilt` (passed in as `hT`, the conclusion of `Tilt.tilt` at this `n`). Lemma `lem:witness` combines them, and
Lemma `lem:energy` (passed in as `hTr`, the conclusion of `tracking_asymptotic` at this `n`) bounds the schedule
failures. The result: `ℙ(T_J > H) ≤ 1/n + (tracking bound)`.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.Main

open TwoChoices Centers

/-- Centers on `[0,H]` are centers on `[0,H']` for `H' ≤ H`. -/
lemma isCenters_mono {ι : Type*} [Fintype ι] {n H H' : ℝ} {y : ι → ℝ → ℝ} (hy : IsCenters n H y)
    (h : H' ≤ H) : IsCenters n H' y := fun i t ht =>
  (hy i t ⟨ht.1, ht.2.trans h⟩).mono (Icc_subset_Icc_right h)

set_option maxHeartbeats 1000000 in
/-- **The branch "many trials", at one `n`.** Let every group start below `V log n`, let `y` be centers on `[0,H]`
from the initial sizes, all at most `3V log n` there, with `H ≤ U·n/log n`, and let `V log n ≤ J ≤ 2V log n + 1`.
Assume the conclusion `hT` of Lemma `lem:tilt` at this `n` (with `C₁ = 3V·e^{3VU}` and schedule
`d_t = D̄_t + log^{3/4} n`) and the conclusion `hTr` of Lemma `lem:energy` at this `n`, with bound `Etr`. If
`n` is large in the explicit sense of `hn1`–`hn3`, then `ℙ(T_J > H) ≤ 1/n + Etr`. -/
theorem trials_at {n : ℕ} [NeZero n] {V U ρ Etr : ℝ} (hV : 1 ≤ V) (c₀ : Config n)
    (hℓ : 1 ≤ log n) (hsmall : ∀ i, (size n i c₀ : ℝ) < V * log n) {H J : ℕ}
    (hH : (H : ℝ) ≤ U * n / log n) (hJ1 : V * log n ≤ J) (hJ2 : (J : ℝ) ≤ 2 * V * log n + 1)
    (y : Fin n → ℝ → ℝ) (hy : IsCenters (n : ℝ) H y) (hy0 : ∀ i, y i 0 = size n i c₀)
    (hb : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, y i t ≤ 3 * V * log n)
    (hT : ∀ (i₀ : Fin n) (j₀ : ℕ), y i₀ 0 = j₀ → 1 ≤ j₀ → j₀ < J →
      (∀ t : ℕ, t ≤ H → Dbar (n : ℝ) y t ≤ y i₀ t + 3 * V * exp (3 * V * U)) →
      (n : ℝ) ^ (-ρ) ≤ 1 - avoid (n := n) J H (fun t => Dbar (n : ℝ) y t + log n ^ ((3 : ℝ) / 4)) H j₀)
    (hTr : (chain n c₀).real {ω | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < ⌈(3 * V + 1 + 1) * log n⌉₊) ∧
          log n ^ ((3 : ℝ) / 4) < |collision n (ω t) - Dbar (n : ℝ) y t|} ≤ Etr)
    (hn1 : 3 * V * log n + log n ≤ n) (hn2 : (2 * V * log n) ^ 2 + 2 * V * log n + 1 ≤ n)
    (hn3 : V * log n ^ 3 ≤ (n : ℝ) * (n : ℝ) ^ (-ρ)) :
    (chain n c₀).real {ω | ∀ t ≤ H, ∀ i, size n i (ω t) < J} ≤ 1 / n + Etr := by
  set ℓ := log (n : ℝ)
  have hnpos : 0 < n := Nat.pos_of_neZero n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hℓ0 : 0 < ℓ := by linarith
  have hb0 : (0 : ℝ) ≤ 3 * V * ℓ := by positivity
  have hpos : ∀ i, 0 ≤ y i 0 := fun i => by rw [hy0]; exact Nat.cast_nonneg _
  have hmass0 : ∑ i, y i 0 = n := by simp_rw [hy0]; exact sum_size n c₀
  -- The quantile group.
  obtain ⟨hj1, hjmass, hjnext, i₀, hi₀⟩ := quantile_spec c₀ hnpos hℓ
  set j₀ := quantile c₀
  -- `D̄ ≤ y_{i₀} + C₁`.
  have hD := dbar_le_trials hnpos hb0 y hy c₀ hy0 hb hi₀
  have hC₁ : ∀ t : ℕ, t ≤ H → Dbar (n : ℝ) y t ≤ y i₀ t + 3 * V * exp (3 * V * U) := by
    intro t ht
    have htm : (t : ℝ) ∈ Icc (0 : ℝ) H := ⟨Nat.cast_nonneg _, by exact_mod_cast ht⟩
    refine (hD t htm).trans (add_le_add (le_refl _) ?_)
    have hexp : exp (3 * V * ℓ * H / n) ≤ exp (3 * V * U) := by
      apply exp_le_exp.2
      rw [div_le_iff₀ hnR]
      have : (H : ℝ) * ℓ ≤ U * n := by rwa [le_div_iff₀ hℓ0] at hH
      nlinarith
    have hm := upperMass_nonneg c₀ (j₀ + 1)
    calc 3 * V * ℓ * exp (3 * V * ℓ * H / n) * upperMass c₀ (j₀ + 1) / n
        ≤ 3 * V * ℓ * exp (3 * V * U) * (n / ℓ) / n := by gcongr
      _ = 3 * V * exp (3 * V * U) := by field_simp
  -- The chosen group's chain reaches `J` with probability at least `n^{-ρ}`.
  have hj₀J : j₀ < J := by
    have h1 : (j₀ : ℝ) < V * ℓ := by rw [← hi₀]; exact hsmall i₀
    exact_mod_cast h1.trans_le hJ1
  have htilt := hT i₀ j₀ (by rw [hy0, hi₀]) hj1 hj₀J hC₁
  -- The schedule, frozen after `H`.
  set d' : ℕ → ℝ := fun t => Dbar (n : ℝ) y (min t H : ℕ) + ℓ ^ ((3 : ℝ) / 4)
  have hagree : ∀ t ≤ H, (fun t : ℕ => Dbar (n : ℝ) y t + ℓ ^ ((3 : ℝ) / 4)) t = d' t := by
    intro t ht; simp only [d', min_eq_left ht]
  rw [avoid_congr hagree] at htilt
  have hDb : ∀ t : ℕ, 0 ≤ Dbar (n : ℝ) y (min t H : ℕ) ∧ Dbar (n : ℝ) y (min t H : ℕ) ≤ 3 * V * ℓ := by
    intro t
    have htm : ((min t H : ℕ) : ℝ) ∈ Icc (0 : ℝ) H := ⟨Nat.cast_nonneg _, by exact_mod_cast min_le_right t H⟩
    refine ⟨by unfold Dbar; positivity, dbar_le_of_le hnR (fun i => centers_nonneg hy i (hpos i) _ htm)
      (hb _ htm) (centers_mass hy hnR.ne' hmass0 _ htm)⟩
  have hw1 : 1 ≤ ℓ ^ ((3 : ℝ) / 4) := one_le_rpow hℓ (by norm_num)
  have hw2 : ℓ ^ ((3 : ℝ) / 4) ≤ ℓ := by
    calc ℓ ^ ((3 : ℝ) / 4) ≤ ℓ ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hℓ (by norm_num)
      _ = ℓ := rpow_one ℓ
  have hJ1' : (1 : ℝ) ≤ J := le_trans (by nlinarith) hJ1
  have hA : ∀ t, Admissible n J (d' t) := by
    intro t
    obtain ⟨h0, h1⟩ := hDb t
    refine ⟨?_, ?_, by exact_mod_cast hJ1', ?_⟩
    · show Dbar (n : ℝ) y (min t H : ℕ) + ℓ ^ ((3 : ℝ) / 4) ≤ n
      linarith
    · have hJm : (J : ℝ) - 1 ≤ 2 * V * ℓ := by linarith
      have hJm0 : 0 ≤ (J : ℝ) - 1 := by linarith
      have : ((J : ℝ) - 1) ^ 2 ≤ (2 * V * ℓ) ^ 2 := pow_le_pow_left₀ hJm0 hJm 2
      have hd1 : 1 ≤ d' t := by show 1 ≤ Dbar (n : ℝ) y (min t H : ℕ) + ℓ ^ ((3 : ℝ) / 4); linarith
      have : (n : ℝ) ≤ n * d' t := le_mul_of_one_le_right hnR.le hd1
      nlinarith [sq_nonneg (2 * V * ℓ)]
    · have : (J : ℝ) ≤ n := by nlinarith [sq_nonneg (2 * V * ℓ)]
      exact_mod_cast this
  -- Lemma `lem:witness` over the groups with at least `j₀` holders.
  set I := Finset.univ.filter (fun i => j₀ ≤ size n i c₀)
  have hWit := witness_exp (H := H) c₀ hA I (fun _ => j₀) (fun i hi => (Finset.mem_filter.1 hi).2)
  have hcard : (n : ℝ) / ℓ ≤ I.card * (V * ℓ) :=
    hjmass.trans (card_ge c₀ j₀ fun i => (hsmall i).le)
  have hsum : I.card * (n : ℝ) ^ (-ρ) ≤ ∑ i ∈ I, (1 - TwoChoices.hW (n := n) J H d' 0 j₀) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [TwoChoices.hW] using htilt) (Nat.cast_nonneg _)
  have hexp : exp (-∑ i ∈ I, (1 - TwoChoices.hW (n := n) J H d' 0 j₀)) ≤ 1 / n := by
    rw [one_div, ← exp_log hnR, ← exp_neg]
    apply exp_le_exp.2
    have hpow : 0 < (n : ℝ) ^ (-ρ) := rpow_pos_of_pos hnR _
    -- `card · n^{-ρ} ≥ n^{1-ρ}/(Vℓ²) ≥ ℓ`.
    have h1 : (n : ℝ) * (n : ℝ) ^ (-ρ) ≤ I.card * (V * ℓ) * ℓ * (n : ℝ) ^ (-ρ) := by
      have : (n : ℝ) ≤ I.card * (V * ℓ) * ℓ := by
        rw [div_le_iff₀ hℓ0] at hcard; linarith
      exact mul_le_mul_of_nonneg_right this hpow.le
    have h2 : V * ℓ ^ 3 ≤ I.card * (n : ℝ) ^ (-ρ) * (V * ℓ ^ 2) := by nlinarith
    have h3 : ℓ ≤ I.card * (n : ℝ) ^ (-ρ) := by
      have hV2 : 0 < V * ℓ ^ 2 := by positivity
      by_contra hlt
      push Not at hlt
      have : I.card * (n : ℝ) ^ (-ρ) * (V * ℓ ^ 2) < ℓ * (V * ℓ ^ 2) := mul_lt_mul_of_pos_right hlt hV2
      nlinarith
    linarith
  -- Tracking.
  have hJJ' : J ≤ ⌈(3 * V + 1 + 1) * ℓ⌉₊ := by
    have : (J : ℝ) ≤ (3 * V + 1 + 1) * ℓ := by nlinarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hsub : {ω : ℕ → Config n | ∀ t ≤ H, ∀ i, size n i (ω t) < J} ⊆
      {ω | ∀ t ≤ H, (∀ i, size n i (ω t) < J) ∧ collision n (ω t) ≤ d' t} ∪
      {ω | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < ⌈(3 * V + 1 + 1) * ℓ⌉₊) ∧
          ℓ ^ ((3 : ℝ) / 4) < |collision n (ω t) - Dbar (n : ℝ) y t|} := by
    intro ω hω
    by_cases hgood : ∀ t ≤ H, (∀ i, size n i (ω t) < J) ∧ collision n (ω t) ≤ d' t
    · exact Or.inl hgood
    · right
      push Not at hgood
      obtain ⟨t, ht, hbad⟩ := hgood
      have hcol := hbad (hω t ht)
      simp only [d', min_eq_left ht] at hcol
      refine ⟨t, ht, fun s hs i => (hω s (hs.trans ht) i).trans_le hJJ', ?_⟩
      rw [lt_abs]; left; linarith
  calc (chain n c₀).real {ω | ∀ t ≤ H, ∀ i, size n i (ω t) < J}
      ≤ (chain n c₀).real ({ω | ∀ t ≤ H, (∀ i, size n i (ω t) < J) ∧ collision n (ω t) ≤ d' t} ∪
          {ω | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < ⌈(3 * V + 1 + 1) * ℓ⌉₊) ∧
            ℓ ^ ((3 : ℝ) / 4) < |collision n (ω t) - Dbar (n : ℝ) y t|}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 1 / n + Etr := add_le_add (hWit.trans hexp) hTr

end ReportFacts.Main

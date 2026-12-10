import ReportFacts.Restart

/-!
# Appendix `sec:moments`: from the uniform probability bound to the mean

Let `β` bound `ℙ_c(T > H)` uniformly over starts `c`. The Markov property at time `H` and induction give
`ℙ_c(T > rH) ≤ β^r` (`geometric_tail`). Summing the tail in blocks of length `H` gives
`𝔼_c[T] = ∑_t ℙ_c(T > t) ≤ H/(1-β)` (`mean_le`).

Here `T` is the first time the chain is in a set `G` (consensus in the report), counted as
`T(ω) = #{t : ω k ∉ G for all k ≤ t}`. This is the first hitting time (`hitTime_eq`) and `∞` if `G` is never hit.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ReportFacts.TwoChoices

variable (n : ℕ) [NeZero n]

omit [NeZero n] in
lemma avoid_adapted (G : Set (Config n)) (H : ℕ) :
    MeasurableSet[hist n H] {ω : ℕ → Config n | ∀ k ≤ H, ω k ∉ G} := by
  have hset : {ω : ℕ → Config n | ∀ k ≤ H, ω k ∉ G} = ⋂ k, ⋂ (_ : k ≤ H), {ω | ω k ∈ Gᶜ} := by
    ext ω; simp
  rw [hset]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk => coord_mem_adapted_le n Gᶜ hk

/-- **Geometric tail.** If `ℙ_c(T > H) ≤ β` for every start `c`, then `ℙ_c(T > rH) ≤ β^r`. -/
theorem geometric_tail (G : Set (Config n)) (H : ℕ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ c, (chain n c).real {ω | ∀ k ≤ H, ω k ∉ G} ≤ β) (r : ℕ) (c : Config n) :
    (chain n c).real {ω | ∀ k ≤ r * H, ω k ∉ G} ≤ β ^ r := by
  induction r generalizing c with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ r ih =>
    set μ := chain n c
    have hA := avoid_adapted n G H
    have hB := measurableSet_avoid n G (r * H)
    have hint : Integrable (fun ω : ℕ → Config n => (chain n (ω H)).real {ω | ∀ k ≤ r * H, ω k ∉ G}) μ :=
      Integrable.of_bound (C := 1)
        ((Measurable.of_discrete (f := fun c : Config n => (chain n c).real
          {ω | ∀ k ≤ r * H, ω k ∉ G})).comp (measurable_pi_apply H)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hsub : {ω : ℕ → Config n | ∀ k ≤ (r + 1) * H, ω k ∉ G}
        ⊆ {ω | ∀ k ≤ H, ω k ∉ G} ∩ shift n H ⁻¹' {ω | ∀ k ≤ r * H, ω k ∉ G} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, shift] at hω ⊢
      refine ⟨fun k hk => hω k (by nlinarith), fun k hk => hω (H + k) (by nlinarith)⟩
    calc μ.real {ω | ∀ k ≤ (r + 1) * H, ω k ∉ G}
        ≤ μ.real ({ω | ∀ k ≤ H, ω k ∉ G} ∩ shift n H ⁻¹' {ω | ∀ k ≤ r * H, ω k ∉ G}) :=
          measureReal_mono hsub
      _ = ∫ ω in {ω | ∀ k ≤ H, ω k ∉ G}, (chain n (ω H)).real {ω | ∀ k ≤ r * H, ω k ∉ G} ∂μ :=
          markov_set n c H hA hB
      _ ≤ ∫ ω in {ω | ∀ k ≤ H, ω k ∉ G}, β ^ r ∂μ :=
          setIntegral_mono_on hint.integrableOn (integrable_const _).integrableOn
            ((hist n).le H _ hA) fun ω _ => ih (ω H)
      _ = β ^ r * μ.real {ω | ∀ k ≤ H, ω k ∉ G} := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ β ^ r * β := mul_le_mul_of_nonneg_left (hβ c) (pow_nonneg hβ0 r)
      _ = β ^ (r + 1) := (pow_succ β r).symm

/-- **Tail sums.** Under the same hypothesis with `β < 1` and `H ≥ 1`, `∑_{t<N} ℙ_c(T > t) ≤ H/(1-β)`. -/
theorem tail_sum_le (G : Set (Config n)) {H : ℕ} (hH : 1 ≤ H) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hβ : ∀ c, (chain n c).real {ω | ∀ k ≤ H, ω k ∉ G} ≤ β) (c : Config n) (N : ℕ) :
    ∑ t ∈ range N, (chain n c).real {ω | ∀ k ≤ t, ω k ∉ G} ≤ H / (1 - β) := by
  set f : ℕ → ℝ := fun t => (chain n c).real {ω | ∀ k ≤ t, ω k ∉ G}
  have hf : ∀ t, f t ≤ β ^ (t / H) := fun t => by
    refine le_trans (measureReal_mono (s₂ := {ω | ∀ k ≤ t / H * H, ω k ∉ G})
      fun ω hω k (hk : k ≤ t / H * H) => hω k (hk.trans (Nat.div_mul_le_self t H)))
      (geometric_tail n G H hβ0 hβ (t / H) c)
  have hblock : ∀ R, ∑ t ∈ range (R * H), β ^ (t / H) = H * ∑ r ∈ range R, β ^ r := by
    intro R
    induction R with
    | zero => simp
    | succ R ih =>
      rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_add]
      congr 1
      rw [sum_congr rfl fun j hj => by
        rw [show (R * H + j) / H = R by
          rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (mem_range.1 hj), zero_add]]]
      rw [sum_const, card_range, nsmul_eq_mul]
  have hgeom : ∀ R, ∑ r ∈ range R, β ^ r ≤ 1 / (1 - β) := fun R => by
    rw [geom_sum_eq hβ1.ne, le_div_iff₀ (by linarith)]
    have : 0 ≤ β ^ R := pow_nonneg hβ0 R
    have e : (β ^ R - 1) / (β - 1) * (1 - β) = 1 - β ^ R := by
      field_simp [show β - 1 ≠ 0 by linarith]; ring
    rw [e]; linarith
  calc ∑ t ∈ range N, f t ≤ ∑ t ∈ range ((N / H + 1) * H), f t := by
        refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 ?_) fun t _ _ => measureReal_nonneg
        have := Nat.lt_div_mul_add (a := N) (b := H) (by omega)
        nlinarith
    _ ≤ ∑ t ∈ range ((N / H + 1) * H), β ^ (t / H) := sum_le_sum fun t _ => hf t
    _ = H * ∑ r ∈ range (N / H + 1), β ^ r := hblock _
    _ ≤ H * (1 / (1 - β)) := mul_le_mul_of_nonneg_left (hgeom _) (Nat.cast_nonneg H)
    _ = H / (1 - β) := by ring

/-- The hitting time of `G`, as `#{t : ω k ∉ G for all k ≤ t}` (`∞` if `G` is never hit). -/
noncomputable def hitTime (G : Set (Config n)) (ω : ℕ → Config n) : ℝ≥0∞ :=
  ∑' t, {ω : ℕ → Config n | ∀ k ≤ t, ω k ∉ G}.indicator 1 ω

omit [NeZero n] in
/-- `hitTime` is the first hitting time. -/
lemma hitTime_eq (G : Set (Config n)) (ω : ℕ → Config n) {K : ℕ} (hK : ω K ∈ G)
    (hbefore : ∀ k < K, ω k ∉ G) : hitTime n G ω = K := by
  have hind : ∀ t, {ω : ℕ → Config n | ∀ k ≤ t, ω k ∉ G}.indicator 1 ω
      = if t ∈ range K then (1 : ℝ≥0∞) else 0 := fun t => by
    by_cases ht : t < K
    · rw [Set.indicator_of_mem (fun k hk => hbefore k (by omega)), Pi.one_apply]
      simp [ht]
    · rw [Set.indicator_of_notMem (fun (h : ∀ k ≤ t, ω k ∉ G) => h K (by omega) hK)]
      simp [ht]
  rw [hitTime, tsum_congr hind, tsum_eq_sum (s := range K) (fun t ht => by simp [ht]),
    sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) fun t ht => by simp [ht]]
  simp

/-- **Mean bound.** If `ℙ_c(T > H) ≤ β < 1` for every start, then `𝔼_c[T] ≤ H/(1-β)`. -/
theorem mean_le (G : Set (Config n)) {H : ℕ} (hH : 1 ≤ H) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hβ : ∀ c, (chain n c).real {ω | ∀ k ≤ H, ω k ∉ G} ≤ β) (c : Config n) :
    ∫⁻ ω, hitTime n G ω ∂(chain n c) ≤ ENNReal.ofReal (H / (1 - β)) := by
  have hmeas : ∀ t, MeasurableSet {ω : ℕ → Config n | ∀ k ≤ t, ω k ∉ G} :=
    fun t => measurableSet_avoid n G t
  unfold hitTime
  rw [lintegral_tsum fun t => (measurable_one.indicator (hmeas t)).aemeasurable]
  simp_rw [lintegral_indicator_one (hmeas _)]
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  have hreal := tail_sum_le n G hH hβ0 hβ1 hβ c N
  rw [← ENNReal.ofReal_toReal (a := ∑ t ∈ range N, (chain n c) {ω | ∀ k ≤ t, ω k ∉ G})
    (ENNReal.sum_ne_top.2 fun t _ => measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ENNReal.toReal_sum fun t _ => measure_ne_top _ _]
  exact hreal

end ReportFacts.TwoChoices

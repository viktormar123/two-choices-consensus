import ReportFacts.QUpper.EntropyDrop
import ReportFacts.QUpper.NormPersist
import ReportFacts.QUpper.Drift

/-!
# The entropy restart for the `q`-sample chain (monograph Lemma `ne:entropy`)

* `present c`: the number of labels held by at least one agent. It never increases (`present_update_le`).
* `entropy_restart`: from a start with at most `K` labels, `(H+1)·ℙ(no consensus by H) ≤ 24K^{q-2}·n·log K`.
  The monograph's mean bound `𝔼T ≤ 72nK^{q-2}log K` in tail form, with constant `24`.
* `entropy_tail`: with `b + 1 ≥ 48K^{q-2}·n·log K`, `ℙ(no consensus by r·b) ≤ 2^{-r}` (eq. `ne:entropy-tail`).
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace ReportFacts.QSample

open ReportFacts.QUpper

variable (n q : ℕ) [NeZero n] [NeZero q]

/-- The number of labels present. -/
def present (c : Config n) : ℕ := #{k | 0 < size n k c}

omit [NeZero n] in
lemma present_filter (c : Config n) : ((univ : Finset (Fin n)).filter fun k => 0 < size n k c) = univ.image c := by
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Finset.card_pos.1 h
    exact ⟨v, (mem_filter.1 hv).2⟩
  · rintro ⟨v, hv⟩
    exact Finset.card_pos.2 ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩⟩

omit [NeZero n] in
lemma present_eq (c : Config n) : present n c = #(univ.image c) := by
  unfold present
  rw [present_filter]

omit [NeZero n] in
/-- Labels are only copied, so the number of labels present never increases. -/
lemma present_update_le (c : Config n) (σ : Samples n q) : present n (update n q c σ) ≤ present n c := by
  rw [present_eq, present_eq]
  refine card_le_card fun k hk => ?_
  obtain ⟨v, -, rfl⟩ := mem_image.1 hk
  rw [update_apply]
  unfold lab
  split_ifs
  · exact mem_image_of_mem c (mem_univ _)
  · exact mem_image_of_mem c (mem_univ _)

omit [NeZero q] in
lemma two_le_present (c : Config n) (h : ¬ TwoChoices.consensus n c) : 2 ≤ present n c := by
  rw [present_eq]
  have : ∃ v w, c v ≠ c w := by
    by_contra h'
    simp only [not_exists, ne_eq, not_not] at h'
    exact h ⟨c 0, fun v => h' v 0⟩
  obtain ⟨v, w, hvw⟩ := this
  exact Finset.one_lt_card.2 ⟨c v, mem_image_of_mem c (mem_univ _), c w, mem_image_of_mem c (mem_univ _), hvw⟩

omit [NeZero n] in
/-- A consensus configuration is fixed by every round. -/
lemma update_consensus (c : Config n) (h : TwoChoices.consensus n c) (σ : Samples n q) : update n q c σ = c := by
  obtain ⟨i, hi⟩ := h
  funext v
  rw [update_apply]
  unfold lab
  split_ifs <;> simp [hi]

/-- `0 ≤ n log n - ent c ≤ n log(present c)`. -/
lemma ent_bounds (c : Config n) :
    0 ≤ n * log n - ent n c ∧ n * log n - ent n c ≤ n * log (present n c) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set P := (univ : Finset (Fin n)).filter fun k => 0 < size n k c with hP
  have hp : (0 : ℝ) < present n c := by
    have : 0 < present n c := by
      rw [present_eq]; exact card_pos.2 ⟨c 0, mem_image_of_mem c (mem_univ _)⟩
    exact_mod_cast this
  have hsumP : ∑ k ∈ P, (size n k c : ℝ) = n := by
    rw [hP, sum_filter_of_ne fun k _ h => Nat.pos_of_ne_zero fun h0 => h (by simp [h0])]
    exact TwoChoices.sum_size n c
  have hentP : ent n c = ∑ k ∈ P, (size n k c : ℝ) * log (size n k c) := by
    unfold ent
    rw [hP, sum_filter_of_ne fun k _ h => Nat.pos_of_ne_zero fun h0 => h (by simp [h0])]
  have hF : n * log n - ent n c = ∑ k ∈ P, (size n k c : ℝ) * (log n - log (size n k c)) := by
    rw [hentP, ← hsumP, sum_mul, ← sum_sub_distrib]
    · refine sum_congr rfl fun k _ => by ring
  have hcard : (#P : ℝ) = present n c := rfl
  constructor
  · rw [hF]
    refine sum_nonneg fun k hk => mul_nonneg (by positivity) (sub_nonneg.2 (log_le_log ?_ ?_))
    · exact_mod_cast (mem_filter.1 hk).2
    · have := frac_le_one n c k; rwa [div_le_one hn] at this
  · rw [hF]
    have hterm : ∀ k ∈ P, (size n k c : ℝ) * (log n - log (size n k c))
        ≤ (size n k c : ℝ) * log (present n c) + (n / present n c - size n k c) := by
      intro k hk
      have hNk : (0 : ℝ) < size n k c := by exact_mod_cast (mem_filter.1 hk).2
      have hpos : 0 < (n : ℝ) / (present n c * size n k c) := by positivity
      have hl := log_le_sub_one_of_pos hpos
      rw [log_div hn.ne' (by positivity), log_mul hp.ne' hNk.ne'] at hl
      have e : (size n k c : ℝ) * ((n : ℝ) / (present n c * size n k c) - 1) = n / present n c - size n k c := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left hl hNk.le]
    calc ∑ k ∈ P, (size n k c : ℝ) * (log n - log (size n k c))
        ≤ ∑ k ∈ P, ((size n k c : ℝ) * log (present n c) + (n / present n c - size n k c)) := sum_le_sum hterm
      _ = n * log (present n c) := by
        rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, hsumP, hcard]
        field_simp
        ring

/-- **Entropy restart.** From a start with at most `K` labels,
`(H+1)·ℙ(no consensus by H) ≤ 24K^{q-2}·n·log K`. -/
theorem entropy_restart (hq : 2 ≤ q) (K : ℕ) (c₀ : Config n) (hc₀ : present n c₀ ≤ K) (H : ℕ) :
    ((H : ℝ) + 1) * (chain n q c₀).real {ω | ∀ k ≤ H, ¬ TwoChoices.consensus n (ω k)}
      ≤ 24 * (K : ℝ) ^ (q - 2) * n * log K := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hK1 : 1 ≤ K := le_trans (by rw [present_eq]; exact card_pos.2 ⟨c₀ 0, mem_image_of_mem c₀ (mem_univ _)⟩) hc₀
  have hKpos : (0 : ℝ) < (K : ℝ) ^ (q - 2) := by positivity
  set S : Set (Config n) := {c | present n c ≤ K}
  set G : Set (Config n) := {c | TwoChoices.consensus n c}
  set F : Config n → ℝ := fun c => n * log n - ent n c
  set δ : ℝ := 1 / (24 * (K : ℝ) ^ (q - 2))
  have hS : ∀ c ∈ S, stepKernel n q c Sᶜ = 0 := by
    intro c hc
    show (sampleLaw n q).map (update n q c) Sᶜ = 0
    rw [Measure.map_apply Measurable.of_discrete (DiscreteMeasurableSpace.forall_measurableSet _)]
    have : update n q c ⁻¹' Sᶜ = ∅ := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
        not_not, S]
      exact (present_update_le n q c σ).trans hc
    rw [this, measure_empty]
  have hdrift : ∀ c ∈ S, (∫ z, F z ∂(stepKernel n q c)) + δ * (if c ∈ G then 0 else 1) ≤ F c := by
    intro c hc
    rw [integral_stepKernel]
    by_cases hG : c ∈ G
    · rw [if_pos hG, mul_zero, add_zero]
      rw [integral_congr_ae (Filter.Eventually.of_forall fun σ => by
        show F (update n q c σ) = F c; rw [update_consensus n q c hG])]
      simp
    · rw [if_neg hG, mul_one]
      have hstep := entropy_step n q hq c K hc (two_le_present n c hG)
      have : ∫ σ, F (update n q c σ) ∂(sampleLaw n q)
          = n * log n - ∫ σ, ent n (update n q c σ) ∂(sampleLaw n q) := by
        simp only [F]
        rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const]
        simp
      rw [this]
      simp only [F]
      linarith
  have h := GChain.hit_of_drift (stepKernel n q) (F := F) (fun c => (ent_bounds n c).1) hS hdrift
    (show c₀ ∈ S from hc₀) H
  rw [← chain_eq] at h
  have hF0 : F c₀ ≤ n * log K := by
    refine (ent_bounds n c₀).2.trans (mul_le_mul_of_nonneg_left (log_le_log ?_ (by exact_mod_cast hc₀)) hn.le)
    rw [present_eq]
    exact_mod_cast card_pos.2 ⟨c₀ 0, mem_image_of_mem c₀ (mem_univ _)⟩
  have h' : δ * ((H : ℝ) + 1) * (chain n q c₀).real {ω | ∀ k ≤ H, ω k ∉ G} ≤ n * log K := h.trans hF0
  have hset : {ω : ℕ → Config n | ∀ k ≤ H, ¬ TwoChoices.consensus n (ω k)} = {ω | ∀ k ≤ H, ω k ∉ G} := rfl
  rw [hset]
  have e : ((H : ℝ) + 1) * (chain n q c₀).real {ω | ∀ k ≤ H, ω k ∉ G}
      = 24 * (K : ℝ) ^ (q - 2) * (δ * ((H : ℝ) + 1) * (chain n q c₀).real {ω | ∀ k ≤ H, ω k ∉ G}) := by
    simp only [δ]
    field_simp
  rw [e]
  have : 24 * (K : ℝ) ^ (q - 2) * (n * log K) = 24 * (K : ℝ) ^ (q - 2) * n * log K := by ring
  rw [← this]
  exact mul_le_mul_of_nonneg_left h' (by positivity)

/-- **Geometric tail** (monograph eq. `ne:entropy-tail`). If `48K^{q-2}·n·log K ≤ b + 1`, then from a start
with at most `K` labels, `ℙ(no consensus by r·b) ≤ 2^{-r}`. -/
theorem entropy_tail (hq : 2 ≤ q) (K b : ℕ) (hb : 48 * (K : ℝ) ^ (q - 2) * n * log K ≤ b + 1) (r : ℕ)
    (c₀ : Config n) (hc₀ : present n c₀ ≤ K) :
    (chain n q c₀).real {ω | ∀ k ≤ r * b, ¬ TwoChoices.consensus n (ω k)} ≤ (1 / 2) ^ r := by
  classical
  set G' : Set (Config n) := {c | TwoChoices.consensus n c ∨ K < present n c}
  have hhalf : ∀ c, (GChain.chain (stepKernel n q) c).real {ω | ∀ k ≤ b, ω k ∉ G'} ≤ 1 / 2 := by
    intro c
    rw [← chain_eq]
    by_cases hc : present n c ≤ K
    · have h := entropy_restart n q hq K c hc b
      have hsub : {ω : ℕ → Config n | ∀ k ≤ b, ω k ∉ G'}
          ⊆ {ω | ∀ k ≤ b, ¬ TwoChoices.consensus n (ω k)} := fun ω hω k hk h' => hω k hk (Or.inl h')
      have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
      calc (chain n q c).real {ω | ∀ k ≤ b, ω k ∉ G'}
          ≤ (chain n q c).real {ω | ∀ k ≤ b, ¬ TwoChoices.consensus n (ω k)} := measureReal_mono hsub
        _ ≤ 1 / 2 := by
          rw [le_div_iff₀ (by norm_num)]
          have hp := measureReal_nonneg (μ := chain n q c) (s := {ω | ∀ k ≤ b, ¬ TwoChoices.consensus n (ω k)})
          nlinarith
    · have hnull : (chain n q c).real {ω | ∀ k ≤ b, ω k ∉ G'} = 0 := by
        rw [measureReal_eq_zero_iff]
        refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (chain_start n q c))
        simp only [Set.mem_setOf_eq]
        intro h0
        exact hω 0 (Nat.zero_le _) (by rw [h0]; exact Or.inr (not_le.1 hc))
      rw [hnull]; norm_num
  have hgeo := GChain.geometric_tail (stepKernel n q) G' b (by norm_num) hhalf r c₀
  rw [← chain_eq] at hgeo
  refine le_trans ?_ hgeo
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hstay : ∀ᵐ ω ∂(chain n q c₀), ∀ k, present n (ω k) ≤ K := by
    rw [ae_all_iff]
    intro k
    refine GChain.ae_stay (stepKernel n q) (S := {c | present n c ≤ K}) (fun c hc => ?_) hc₀ k
    show (sampleLaw n q).map (update n q c) _ = 0
    rw [Measure.map_apply Measurable.of_discrete (DiscreteMeasurableSpace.forall_measurableSet _)]
    have : update n q c ⁻¹' {c | present n c ≤ K}ᶜ = ∅ := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
        not_not]
      exact (present_update_le n q c σ).trans hc
    rw [this, measure_empty]
  filter_upwards [hstay] with ω hω
  intro h k hk hG
  rcases hG with hG | hG
  · exact h k hk hG
  · exact absurd (hω k) (not_le.2 hG)

end ReportFacts.QSample

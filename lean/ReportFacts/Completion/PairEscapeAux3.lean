import ReportFacts.Completion.Statements

/-!
# Helpers for `PairEscape.lean` (L6): chain plumbing

* `peStay`: the path event `{∀ k ≤ t, ω k ∈ A}`; it is `𝓕_t`-measurable.
* `integrable_ind_pair`, `pair_tower`: for a `𝓕_t`-measurable set `S`,
  `𝔼[1_S·F(C_t, C_{t+1})] = 𝔼[1_S·∫F(C_t, update(C_t, σ))dσ]`.
* `path_bound`: the pointwise bound on the stopped telescoping sum.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.CompletionProof

open TwoChoices

/-- The chain stays in `A` up to time `t`. -/
def peStay {α : Type*} (A : Set α) (t : ℕ) : Set (ℕ → α) := {ω | ∀ k ≤ t, ω k ∈ A}

lemma stay_anti {α : Type*} (A : Set α) {s t : ℕ} (h : s ≤ t) : peStay A t ⊆ peStay A s :=
  fun _ hω k hk => hω k (hk.trans h)

variable {n : ℕ}

lemma peStay_meas (A : Set (Config n)) (t : ℕ) : MeasurableSet[hist n t] (peStay A t) := by
  have : peStay A t = ⋂ k ∈ Finset.range (t + 1), {ω : ℕ → Config n | ω k ∈ A} := by
    ext ω; simp [peStay]
  rw [this]
  refine Finset.measurableSet_biInter _ fun k hk => ?_
  exact (hist n).mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) _ (coord_mem_adapted n A k)

variable [NeZero n]

omit [NeZero n] in
lemma integrable_ind_pair (μ : Measure (ℕ → Config n)) [IsProbabilityMeasure μ] {S : Set (ℕ → Config n)}
    (hS : MeasurableSet S) (F : Config n → Config n → ℝ) (t : ℕ) :
    Integrable (fun ω => S.indicator 1 ω * F (ω t) (ω (t + 1))) μ := by
  have hYm : Measurable fun ω : ℕ → Config n => F (ω t) (ω (t + 1)) :=
    show Measurable (Function.uncurry F ∘ fun ω : ℕ → Config n => (ω t, ω (t + 1))) from
    (Measurable.of_discrete (f := Function.uncurry F)).comp
      ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
  refine Integrable.of_bound (C := ∑ a, ∑ b, |F a b|)
    (((measurable_const.indicator hS).mul hYm).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hF : |F (ω t) (ω (t + 1))| ≤ ∑ a, ∑ b, |F a b| :=
    (Finset.single_le_sum (f := fun b => |F (ω t) b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, |F a b|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _))
  have hI : |S.indicator (1 : (ℕ → Config n) → ℝ) ω| ≤ 1 := by
    by_cases h : ω ∈ S <;> simp [h]
  nlinarith [abs_nonneg (S.indicator (1 : (ℕ → Config n) → ℝ) ω), abs_nonneg (F (ω t) (ω (t + 1)))]

/-- **Tower property for a function of two consecutive states, on an `𝓕_t` event.** -/
lemma pair_tower (c₀ : Config n) {t : ℕ} {S : Set (ℕ → Config n)} (hS : MeasurableSet[hist n t] S)
    (F : Config n → Config n → ℝ) :
    ∫ ω, S.indicator 1 ω * F (ω t) (ω (t + 1)) ∂(chain n c₀)
      = ∫ ω, S.indicator 1 ω * ∫ σ, F (ω t) (update n (ω t) σ) ∂(sampleLaw n) ∂(chain n c₀) := by
  set μ := chain n c₀
  have hW : StronglyMeasurable[hist n t] (S.indicator (1 : (ℕ → Config n) → ℝ)) :=
    stronglyMeasurable_const.indicator hS
  have hSm : MeasurableSet S := (hist n).le t _ hS
  have hYint : Integrable (fun ω : ℕ → Config n => F (ω t) (ω (t + 1))) μ := by
    simpa using integrable_ind_pair μ (MeasurableSet.univ) F t
  have hWY := integrable_ind_pair μ hSm F t
  have h := integral_condExp (μ := μ) ((hist n).le t)
    (f := S.indicator (1 : (ℕ → Config n) → ℝ) * fun ω => F (ω t) (ω (t + 1)))
  refine (h.symm.trans ?_)
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hW hWY hYint,
    chain_condExp_pair n c₀ F t] with ω h1 h2
  rw [h1, Pi.mul_apply, h2]

omit [NeZero n] in
/-- **Pointwise bound on the stopped telescoping sum.** -/
lemma path_bound {α : Type*} (A : Set α) (f : α → ℝ) (T : α → α → ℝ) (K : ℝ) (hT : ∀ a b, 0 ≤ T a b)
    (hkey : ∀ a ∈ A, ∀ b, f b ≤ K + 2 * T a b) (ω : ℕ → α) (h0 : f (ω 0) ≤ K) (W : ℕ) :
    ((∀ s < W, ω s ∈ A) →
        f (ω 0) + ∑ t ∈ Finset.range W, (peStay A t).indicator 1 ω * (f (ω (t + 1)) - f (ω t)) = f (ω W)) ∧
      f (ω 0) + ∑ t ∈ Finset.range W, (peStay A t).indicator 1 ω * (f (ω (t + 1)) - f (ω t))
        ≤ K + 2 * ∑ t ∈ Finset.range W, (peStay A t).indicator 1 ω * T (ω t) (ω (t + 1)) := by
  induction W with
  | zero => simpa using h0
  | succ W ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    by_cases hG : ω ∈ peStay A W
    · have hW' : ∀ s < W, ω s ∈ A := fun s hs => hG s hs.le
      rw [indicator_of_mem hG, ← add_assoc, ih1 hW']
      refine ⟨fun _ => by simp, ?_⟩
      have hk := hkey (ω W) (hG W le_rfl) (ω (W + 1))
      have hs : 0 ≤ ∑ t ∈ Finset.range W, (peStay A t).indicator 1 ω * T (ω t) (ω (t + 1)) :=
        Finset.sum_nonneg fun t _ => mul_nonneg (by by_cases h : ω ∈ peStay A t <;> simp [h]) (hT _ _)
      simp only [Pi.one_apply, one_mul]
      linarith
    · rw [indicator_of_notMem hG]
      refine ⟨fun h => absurd (fun k hk => h k (Nat.lt_succ_of_le hk)) hG, ?_⟩
      simp only [zero_mul, add_zero]
      exact ih2

end ReportFacts.CompletionProof

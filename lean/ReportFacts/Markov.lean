import ReportFacts.Witness

/-!
# The Markov property of the 2-Choices chain

The report restarts its lemmas at later times ("restart Lemma~X at that hit"). This needs the Markov property:
given the history up to time `s`, the path after `s` is a fresh chain started at `C_s`.

`traj_map_shift` states that, from any history `x` up to time `s`, the shifted path `k ↦ C_{s+k}` has the law
`chain (x s)`. The proof compares finite marginals by induction, one round at a time, and uses the uniqueness
of the Ionescu-Tulcea projective limit.
-/

open MeasureTheory ProbabilityTheory Finset Preorder

namespace ReportFacts.TwoChoices

variable (n : ℕ) [NeZero n]

/-- The path after time `s`: `k ↦ ω (s + k)`. -/
def shift (s : ℕ) (ω : ℕ → Config n) : ℕ → Config n := fun k => ω (s + k)

omit [NeZero n] in
lemma measurable_shift (s : ℕ) : Measurable (shift n s) :=
  measurable_pi_iff.2 fun k => measurable_pi_apply (s + k)

/-- The window `s, …, s + b` of a history up to time `m ≥ s + b`, reindexed from `0`. -/
def reindex (s : ℕ) {m b : ℕ} (h : s + b ≤ m) (z : Π _ : Iic m, Config n) : Π _ : Iic b, Config n :=
  fun k => z ⟨s + k.1, mem_Iic.2 (by have := mem_Iic.1 k.2; omega)⟩

omit [NeZero n] in
lemma measurable_reindex (s : ℕ) {m b : ℕ} (h : s + b ≤ m) : Measurable (reindex n s h) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- The partial-trajectory kernels of the chain. -/
noncomputable abbrev ptraj (a b : ℕ) := Kernel.partialTraj (X := fun _ => Config n) (roundKernel n) a b

/-- One round from time `s + b`, reindexed, is one round from time `b`: the chain is time-homogeneous. -/
lemma one_round_reindex (s b : ℕ) (z : Π _ : Iic (s + b), Config n) :
    (ptraj n (s + b) (s + b + 1) z).map (reindex n s (le_refl (s + b + 1)))
      = ptraj n b (b + 1) (reindex n s (le_refl (s + b)) z) := by
  rw [ptraj, ptraj, Kernel.partialTraj_succ_self, Kernel.partialTraj_succ_self,
    Kernel.map_apply _ (by fun_prop), Kernel.map_apply _ (by fun_prop),
    Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.dirac_prod,
    Kernel.map_apply _ (by fun_prop), Kernel.map_apply _ (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext w k
  simp only [Function.comp_apply, reindex, IicProdIoc, MeasurableEquiv.piSingleton,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  have hk := mem_Iic.1 k.2
  by_cases h : k.1 ≤ b
  · simp [h, show s + k.1 ≤ s + b by omega]
  · simp [h, show ¬ s + k.1 ≤ s + b by omega]

/-- From a history `x` up to time `s`, the window `s, …, s + b` has the law of the chain's first `b` rounds
started at `x s`. -/
lemma ptraj_reindex (s : ℕ) (x : Π _ : Iic s, Config n) (b : ℕ) :
    (ptraj n s (s + b) x).map (reindex n s (le_refl (s + b)))
      = ptraj n 0 b (fun _ => x ⟨s, mem_Iic.2 le_rfl⟩) := by
  induction b with
  | zero =>
    rw [ptraj, ptraj, Kernel.partialTraj_le (by omega : s + 0 ≤ s), Kernel.partialTraj_self,
      Kernel.deterministic_apply, Kernel.id_apply, Measure.map_dirac' (measurable_reindex n s _)]
    congr 1
    funext k
    have hk : k.1 = 0 := by have := mem_Iic.1 k.2; omega
    simp only [reindex, frestrictLe₂, restrict₂]
    exact congrArg x (Subtype.ext (by simp [hk]))
  | succ b ih =>
    have hc : ptraj n s (s + (b + 1)) = ptraj n (s + b) (s + b + 1) ∘ₖ ptraj n s (s + b) :=
      Kernel.partialTraj_succ_eq_comp (Nat.le_add_right s b)
    have hk : (ptraj n (s + b) (s + b + 1)).map (reindex n s (le_refl (s + b + 1)))
        = (ptraj n b (b + 1)).comap (reindex n s (le_refl (s + b))) (measurable_reindex n s _) := by
      ext1 z
      rw [Kernel.map_apply _ (measurable_reindex n s _), Kernel.comap_apply, one_round_reindex]
    rw [hc, ← Kernel.map_apply _ (measurable_reindex n s _), Kernel.map_comp, hk,
      ← Kernel.comp_map _ _ (measurable_reindex n s _), Kernel.comp_apply,
      Kernel.map_apply _ (measurable_reindex n s _), ih, ← Kernel.comp_apply,
      ← Kernel.partialTraj_succ_eq_comp (Nat.zero_le b)]

/-- **Markov property.** From any history `x` up to time `s`, the path `k ↦ C_{s+k}` is a chain started at
`x s`. -/
theorem traj_map_shift (s : ℕ) (x : Π _ : Iic s, Config n) :
    (Kernel.traj (X := fun _ => Config n) (roundKernel n) s x).map (shift n s)
      = chain n (x ⟨s, mem_Iic.2 le_rfl⟩) := by
  have hlim := Kernel.isProjectiveLimit_trajFun (X := fun _ => Config n) (roundKernel n) 0
    (fun _ => x ⟨s, mem_Iic.2 le_rfl⟩)
  have : ∀ k, IsProbabilityMeasure (Kernel.partialTraj (X := fun _ : ℕ => Config n)
      (roundKernel n) 0 k (fun _ => x ⟨s, mem_Iic.2 le_rfl⟩)) := fun k => inferInstance
  have : ∀ I, IsFiniteMeasure (inducedFamily (X := fun _ : ℕ => Config n) (fun k =>
      Kernel.partialTraj (X := fun _ : ℕ => Config n) (roundKernel n) 0 k
        (fun _ => x ⟨s, mem_Iic.2 le_rfl⟩)) I) := fun I => inferInstance
  refine (hlim.unique ?_).symm
  rw [isProjectiveLimit_nat_iff (Kernel.isProjectiveMeasureFamily_partialTraj _ _)]
  intro b
  rw [inducedFamily_Iic, Measure.map_map (measurable_frestrictLe b) (measurable_shift n s)]
  have hcomp : frestrictLe b ∘ shift n s
      = reindex n s (le_refl (s + b)) ∘ frestrictLe (π := fun _ : ℕ => Config n) (s + b) := by
    funext ω k; rfl
  rw [hcomp, ← Measure.map_map (measurable_reindex n s _) (measurable_frestrictLe _),
    ← Kernel.map_apply _ (measurable_frestrictLe _), Kernel.traj_map_frestrictLe, ptraj_reindex]

/-- **Markov property, set form.** For an event `A` of the history up to `s` and an event `B` of paths,
`ℙ(A and the path after s lies in B) = ∫_A ℙ_{C_s}(B)`. -/
theorem markov_set (c₀ : Config n) (s : ℕ) {A : Set (ℕ → Config n)} (hA : MeasurableSet[hist n s] A)
    {B : Set (ℕ → Config n)} (hB : MeasurableSet B) :
    (chain n c₀).real (A ∩ shift n s ⁻¹' B) = ∫ ω in A, (chain n (ω s)).real B ∂(chain n c₀) := by
  have hS : MeasurableSet (shift n s ⁻¹' B) := measurable_shift n s hB
  have hf : Integrable ((shift n s ⁻¹' B).indicator (1 : (ℕ → Config n) → ℝ)) (chain n c₀) :=
    (integrable_const (1 : ℝ)).indicator hS
  have h := Kernel.condExp_traj (X := fun _ => Config n) (κ := roundKernel n) (x₀ := fun _ => c₀)
    (Nat.zero_le s) hf
  calc (chain n c₀).real (A ∩ shift n s ⁻¹' B)
      = ∫ ω in A, (shift n s ⁻¹' B).indicator (1 : (ℕ → Config n) → ℝ) ω ∂(chain n c₀) := by
        rw [integral_indicator_one hS, measureReal_restrict_apply hS, Set.inter_comm]
    _ = ∫ ω in A, (chain n c₀)[(shift n s ⁻¹' B).indicator (1 : (ℕ → Config n) → ℝ) | hist n s] ω
          ∂(chain n c₀) := (setIntegral_condExp ((hist n).le s) hf hA).symm
    _ = ∫ ω in A, (chain n (ω s)).real B ∂(chain n c₀) := by
        refine setIntegral_congr_ae (((hist n).le s) _ hA) ?_
        filter_upwards [h] with ω hω _
        refine hω.trans ?_
        rw [integral_indicator_one hS, ← map_measureReal_apply (measurable_shift n s) hB,
          traj_map_shift]
        rfl

omit [NeZero n] in
lemma coord_mem_adapted (S : Set (Config n)) (s : ℕ) : MeasurableSet[hist n s] {ω | ω s ∈ S} := by
  have hcomp : (fun ω : ℕ → Config n => ω s)
      = (fun x : Π _ : Iic s, Config n => x ⟨s, mem_Iic.2 le_rfl⟩) ∘ frestrictLe s := rfl
  have hm : Measurable[hist n s] fun ω : ℕ → Config n => ω s := by
    rw [hcomp, hist, Filtration.piLE_eq_comap_frestrictLe]
    exact (measurable_pi_apply _).comp (comap_measurable _)
  exact hm (DiscreteMeasurableSpace.forall_measurableSet S)

/-- **Strong Markov bound.** Let `τ` be a stopping time. If every start in `S` gives the path event `B`
probability at most `δ`, then the event "`τ ≤ H`, `C_τ ∈ S`, and the path after `τ` lies in `B`" has probability
at most `δ`. This is the report's "restart Lemma X at that time", with the lemma uniform over starts in `S`. -/
theorem strong_markov_le (c₀ : Config n) (τ : (ℕ → Config n) → ℕ)
    (hτ : ∀ s, MeasurableSet[hist n s] {ω | τ ω = s}) (S : Set (Config n))
    {B : Set (ℕ → Config n)} (hB : MeasurableSet B) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ c ∈ S, (chain n c).real B ≤ δ) (H : ℕ) :
    (chain n c₀).real {ω | τ ω ≤ H ∧ ω (τ ω) ∈ S ∧ shift n (τ ω) ω ∈ B} ≤ δ := by
  set μ := chain n c₀
  let A : ℕ → Set (ℕ → Config n) := fun s => {ω | τ ω = s} ∩ {ω | ω s ∈ S}
  have hA : ∀ s, MeasurableSet[hist n s] (A s) := fun s => (hτ s).inter (coord_mem_adapted n S s)
  have hA' : ∀ s, MeasurableSet (A s) := fun s => (hist n).le s _ (hA s)
  have hset : {ω | τ ω ≤ H ∧ ω (τ ω) ∈ S ∧ shift n (τ ω) ω ∈ B}
      = ⋃ s ∈ Finset.range (H + 1), A s ∩ shift n s ⁻¹' B := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Finset.mem_range, A]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨τ ω, by omega, ⟨rfl, h2⟩, h3⟩
    · rintro ⟨s, hs, ⟨rfl, h2⟩, h3⟩
      exact ⟨by omega, h2, h3⟩
  have hint : ∀ s, Integrable (fun ω : ℕ → Config n => (chain n (ω s)).real B) μ := fun s =>
    Integrable.of_bound (C := 1)
      ((Measurable.of_discrete (f := fun c : Config n => (chain n c).real B)).comp
        (measurable_pi_apply s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hone : ∀ s, μ.real (A s ∩ shift n s ⁻¹' B) ≤ δ * μ.real (A s) := fun s => by
    rw [markov_set n c₀ s (hA s) hB, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (hint s).integrableOn (integrable_const δ).integrableOn (hA' s) ?_
    rintro ω ⟨-, hω⟩
    exact hδ _ hω
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (H + 1))) A := by
    intro s _ t _ hst
    refine Set.disjoint_left.2 fun ω h1 h2 => hst ?_
    exact h1.1.symm.trans h2.1
  rw [hset]
  calc μ.real (⋃ s ∈ Finset.range (H + 1), A s ∩ shift n s ⁻¹' B)
      ≤ ∑ s ∈ Finset.range (H + 1), μ.real (A s ∩ shift n s ⁻¹' B) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.range (H + 1), δ * μ.real (A s) := Finset.sum_le_sum fun s _ => hone s
    _ = δ * μ.real (⋃ s ∈ Finset.range (H + 1), A s) := by
        rw [← Finset.mul_sum, measureReal_biUnion_finset hdisj fun s _ => hA' s]
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left measureReal_le_one hδ0
    _ = δ := mul_one δ

end ReportFacts.TwoChoices

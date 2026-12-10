import ReportFacts.Moments
import ReportFacts.Energy

/-!
# Chains on configurations driven by any one-round kernel

The 2-Choices files prove the Markov property, the strong Markov bound, the restart at a hitting time, the
geometric tail and the one-round conditional expectations for `TwoChoices.chain`. Their proofs use only that
round `t + 1` is drawn from a fixed Markov kernel `κ` applied to the configuration at time `t`. This file proves
them once for any such `κ`, so that the `q`-sample chain (`QSample.chain = GChain.chain (QSample.stepKernel n q)`,
by definition) and any later variant inherit them.

The proofs are those of `Markov.lean`, `Restart.lean`, `Moments.lean`, `Witness.lean` (`chain_condExp_next`),
`GroupNoise.lean` (`chain_condExp_pair`) and `Energy.lean` (`chain_tower`) with `roundKernel n` replaced by
`round κ`.
-/

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace ReportFacts.GChain

open TwoChoices (Config hist shift reindex)

variable {n : ℕ} (κ : Kernel (Config n) (Config n)) [IsMarkovKernel κ]

/-- Round `t + 1` given the history up to time `t`. -/
noncomputable def round (t : ℕ) : Kernel (Π _ : Iic t, Config n) (Config n) :=
  κ.comap (fun x => x ⟨t, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

instance (t : ℕ) : IsMarkovKernel (round κ t) := by unfold round; infer_instance

/-- The law of the trajectory started from `c₀` (Ionescu-Tulcea). -/
noncomputable def chain (c₀ : Config n) : Measure (ℕ → Config n) :=
  Kernel.traj (X := fun _ => Config n) (round κ) 0 (fun _ => c₀)

instance (c₀ : Config n) : IsProbabilityMeasure (chain κ c₀) := by unfold chain; infer_instance

lemma chain_start (c₀ : Config n) : ∀ᵐ ω ∂(chain κ c₀), ω 0 = c₀ := by
  have hmap : (chain κ c₀).map (frestrictLe 0) = Measure.dirac (fun _ => c₀) := by
    rw [chain, ← Kernel.map_apply _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe_of_le le_rfl, Kernel.deterministic_apply]
    rfl
  have h : ∀ᵐ x ∂(chain κ c₀).map (frestrictLe 0), x ⟨0, mem_Iic.2 le_rfl⟩ = c₀ := by
    rw [hmap, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  exact ae_of_ae_map (measurable_frestrictLe 0).aemeasurable h

/-! ### One round -/

/-- Given the history up to `t`, a function of the next configuration has conditional mean
`∫ F d κ(C_t)`. -/
lemma condExp_next (c₀ : Config n) (F : Config n → ℝ) (t : ℕ) :
    (chain κ c₀)[fun ω => F (ω (t + 1)) | hist n t]
      =ᵐ[chain κ c₀] fun ω => ∫ z, F z ∂(κ (ω t)) := by
  have hint : Integrable (fun ω : ℕ → Config n => F (ω (t + 1))) (chain κ c₀) := by
    refine Integrable.of_bound (C := ∑ z, |F z|) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((Measurable.of_discrete (f := F)).comp
        (measurable_pi_apply (X := fun _ : ℕ => Config n) (t + 1))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact single_le_sum (f := fun z => |F z|) (fun z _ => abs_nonneg _) (mem_univ _)
  have h := Kernel.condExp_traj (X := fun _ => Config n) (κ := round κ) (x₀ := fun _ => c₀)
    (Nat.zero_le t) hint
  filter_upwards [h] with ω hω
  refine hω.trans ?_
  have hmeas : Measurable fun y : ℕ → Config n => y (t + 1) := measurable_pi_apply _
  rw [← integral_map hmeas.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    ← Kernel.map_apply _ hmeas, Kernel.map_traj_succ_self]
  rfl

/-- Given the history up to `t`, a function of `(C_t, C_{t+1})` has conditional mean `∫ F(C_t, ·) d κ(C_t)`. -/
lemma condExp_pair (c₀ : Config n) (F : Config n → Config n → ℝ) (t : ℕ) :
    (chain κ c₀)[fun ω => F (ω t) (ω (t + 1)) | hist n t]
      =ᵐ[chain κ c₀] fun ω => ∫ z, F (ω t) z ∂(κ (ω t)) := by
  classical
  set μ := chain κ c₀
  let A : Config n → (ℕ → Config n) → ℝ := fun c ω => if ω t = c then 1 else 0
  have hdecomp : (fun ω : ℕ → Config n => F (ω t) (ω (t + 1)))
      = ∑ c, fun ω => A c ω * F c (ω (t + 1)) := by
    funext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (ω t) (fun c _ hc => by simp [A, Ne.symm hc])
      (by simp)]
    simp [A]
  have hAm : ∀ c, StronglyMeasurable[hist n t] (A c) := fun c =>
    (TwoChoices.coord_adapted n (fun z => if z = c then (1 : ℝ) else 0) le_rfl).stronglyMeasurable
  have hA1 : ∀ c ω, |A c ω| ≤ 1 := fun c ω => by by_cases h : ω t = c <;> simp [A, h]
  have hAm' : ∀ c, StronglyMeasurable (A c) := fun c => (hAm c).mono ((hist n).le t)
  have hint : ∀ c, Integrable (fun ω : ℕ → Config n => F c (ω (t + 1))) μ := fun c =>
    TwoChoices.integrable_of_bdd (TwoChoices.coord_measurable n (F c) (t + 1)).stronglyMeasurable
      (fun ω => TwoChoices.abs_le_sum_abs (F c) (ω (t + 1))) μ
  have hprod : ∀ c, Integrable (fun ω : ℕ → Config n => A c ω * F c (ω (t + 1))) μ := fun c =>
    TwoChoices.integrable_mul_coord (hAm' c) (hA1 c) (F c) (t + 1) μ
  have heach : ∀ c, μ[fun ω => A c ω * F c (ω (t + 1)) | hist n t]
      =ᵐ[μ] fun ω => A c ω * ∫ z, F c z ∂(κ (ω t)) := fun c => by
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := hist n t) (μ := μ) (hAm c)
      (hprod c) (hint c)
    filter_upwards [h1, condExp_next κ c₀ (F c) t] with ω h1 h2
    rw [show (fun ω => A c ω * F c (ω (t + 1))) = A c * fun ω => F c (ω (t + 1)) from rfl, h1,
      Pi.mul_apply, h2]
  rw [hdecomp]
  refine (condExp_finsetSum (fun c _ => hprod c) _).trans ?_
  filter_upwards [Filter.eventually_all.2 heach] with ω hω
  rw [Finset.sum_apply]
  simp_rw [hω]
  rw [Finset.sum_eq_single (ω t) (fun c _ hc => by simp [A, Ne.symm hc]) (by simp)]
  simp [A]

/-- **Tower property for one round.** For a bounded `𝓕_t`-measurable `W`:
`𝔼[W·F(C_{t+1})] = 𝔼[W·∫F dκ(C_t)]`. -/
lemma tower (c₀ : Config n) {t : ℕ} {W : (ℕ → Config n) → ℝ}
    (hW : StronglyMeasurable[hist n t] W) {C : ℝ} (hWb : ∀ ω, |W ω| ≤ C) (F : Config n → ℝ) :
    ∫ ω, W ω * F (ω (t + 1)) ∂(chain κ c₀)
      = ∫ ω, W ω * ∫ z, F z ∂(κ (ω t)) ∂(chain κ c₀) := by
  set μ := chain κ c₀
  have hWm : StronglyMeasurable W := hW.mono ((hist n).le t)
  have hYint : Integrable (fun ω : ℕ → Config n => F (ω (t + 1))) μ := by
    simpa using TwoChoices.integrable_mul_coord (A := fun _ => 1) stronglyMeasurable_const
      (by simp) F (t + 1) μ
  have hWYint : Integrable ((W * fun ω : ℕ → Config n => F (ω (t + 1)))) μ := by
    refine Integrable.of_bound (C := C * ∑ z, |F z|)
      (hWm.mul (TwoChoices.coord_measurable n F (t + 1)).stronglyMeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul (hWb ω) (TwoChoices.abs_le_sum_abs F _) (abs_nonneg _)
      ((abs_nonneg _).trans (hWb ω))
  have h := integral_condExp (μ := μ) ((hist n).le t) (f := W * fun ω => F (ω (t + 1)))
  refine (h.symm.trans ?_)
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hW hWYint hYint,
    condExp_next κ c₀ F t] with ω h1 h2
  rw [h1, Pi.mul_apply, h2]

/-! ### Markov property -/

/-- The partial-trajectory kernels of the chain. -/
noncomputable abbrev ptraj (a b : ℕ) := Kernel.partialTraj (X := fun _ => Config n) (round κ) a b

lemma one_round_reindex (s b : ℕ) (z : Π _ : Iic (s + b), Config n) :
    (ptraj κ (s + b) (s + b + 1) z).map (reindex n s (le_refl (s + b + 1)))
      = ptraj κ b (b + 1) (reindex n s (le_refl (s + b)) z) := by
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

lemma ptraj_reindex (s : ℕ) (x : Π _ : Iic s, Config n) (b : ℕ) :
    (ptraj κ s (s + b) x).map (reindex n s (le_refl (s + b)))
      = ptraj κ 0 b (fun _ => x ⟨s, mem_Iic.2 le_rfl⟩) := by
  induction b with
  | zero =>
    rw [ptraj, ptraj, Kernel.partialTraj_le (by omega : s + 0 ≤ s), Kernel.partialTraj_self,
      Kernel.deterministic_apply, Kernel.id_apply,
      Measure.map_dirac' (TwoChoices.measurable_reindex n s _)]
    congr 1
    funext k
    have hk : k.1 = 0 := by have := mem_Iic.1 k.2; omega
    simp only [reindex, frestrictLe₂, restrict₂]
    exact congrArg x (Subtype.ext (by simp [hk]))
  | succ b ih =>
    have hc : ptraj κ s (s + (b + 1)) = ptraj κ (s + b) (s + b + 1) ∘ₖ ptraj κ s (s + b) :=
      Kernel.partialTraj_succ_eq_comp (Nat.le_add_right s b)
    have hk : (ptraj κ (s + b) (s + b + 1)).map (reindex n s (le_refl (s + b + 1)))
        = (ptraj κ b (b + 1)).comap (reindex n s (le_refl (s + b)))
          (TwoChoices.measurable_reindex n s _) := by
      ext1 z
      rw [Kernel.map_apply _ (TwoChoices.measurable_reindex n s _), Kernel.comap_apply,
        one_round_reindex]
    rw [hc, ← Kernel.map_apply _ (TwoChoices.measurable_reindex n s _), Kernel.map_comp, hk,
      ← Kernel.comp_map _ _ (TwoChoices.measurable_reindex n s _), Kernel.comp_apply,
      Kernel.map_apply _ (TwoChoices.measurable_reindex n s _), ih, ← Kernel.comp_apply,
      ← Kernel.partialTraj_succ_eq_comp (Nat.zero_le b)]

/-- **Markov property.** From any history `x` up to time `s`, the path `k ↦ C_{s+k}` is a chain started at
`x s`. -/
theorem traj_map_shift (s : ℕ) (x : Π _ : Iic s, Config n) :
    (Kernel.traj (X := fun _ => Config n) (round κ) s x).map (shift n s)
      = chain κ (x ⟨s, mem_Iic.2 le_rfl⟩) := by
  have hlim := Kernel.isProjectiveLimit_trajFun (X := fun _ => Config n) (round κ) 0
    (fun _ => x ⟨s, mem_Iic.2 le_rfl⟩)
  have : ∀ k, IsProbabilityMeasure (Kernel.partialTraj (X := fun _ : ℕ => Config n)
      (round κ) 0 k (fun _ => x ⟨s, mem_Iic.2 le_rfl⟩)) := fun k => inferInstance
  have : ∀ I, IsFiniteMeasure (inducedFamily (X := fun _ : ℕ => Config n) (fun k =>
      Kernel.partialTraj (X := fun _ : ℕ => Config n) (round κ) 0 k
        (fun _ => x ⟨s, mem_Iic.2 le_rfl⟩)) I) := fun I => inferInstance
  refine (hlim.unique ?_).symm
  rw [isProjectiveLimit_nat_iff (Kernel.isProjectiveMeasureFamily_partialTraj _ _)]
  intro b
  rw [inducedFamily_Iic, Measure.map_map (measurable_frestrictLe b) (TwoChoices.measurable_shift n s)]
  have hcomp : frestrictLe b ∘ shift n s
      = reindex n s (le_refl (s + b)) ∘ frestrictLe (π := fun _ : ℕ => Config n) (s + b) := by
    funext ω k; rfl
  rw [hcomp, ← Measure.map_map (TwoChoices.measurable_reindex n s _) (measurable_frestrictLe _),
    ← Kernel.map_apply _ (measurable_frestrictLe _), Kernel.traj_map_frestrictLe, ptraj_reindex]

/-- **Markov property, set form.** `ℙ(A and the path after s lies in B) = ∫_A ℙ_{C_s}(B)`. -/
theorem markov_set (c₀ : Config n) (s : ℕ) {A : Set (ℕ → Config n)} (hA : MeasurableSet[hist n s] A)
    {B : Set (ℕ → Config n)} (hB : MeasurableSet B) :
    (chain κ c₀).real (A ∩ shift n s ⁻¹' B) = ∫ ω in A, (chain κ (ω s)).real B ∂(chain κ c₀) := by
  have hS : MeasurableSet (shift n s ⁻¹' B) := TwoChoices.measurable_shift n s hB
  have hf : Integrable ((shift n s ⁻¹' B).indicator (1 : (ℕ → Config n) → ℝ)) (chain κ c₀) :=
    (integrable_const (1 : ℝ)).indicator hS
  have h := Kernel.condExp_traj (X := fun _ => Config n) (κ := round κ) (x₀ := fun _ => c₀)
    (Nat.zero_le s) hf
  calc (chain κ c₀).real (A ∩ shift n s ⁻¹' B)
      = ∫ ω in A, (shift n s ⁻¹' B).indicator (1 : (ℕ → Config n) → ℝ) ω ∂(chain κ c₀) := by
        rw [integral_indicator_one hS, measureReal_restrict_apply hS, Set.inter_comm]
    _ = ∫ ω in A, (chain κ c₀)[(shift n s ⁻¹' B).indicator (1 : (ℕ → Config n) → ℝ) | hist n s] ω
          ∂(chain κ c₀) := (setIntegral_condExp ((hist n).le s) hf hA).symm
    _ = ∫ ω in A, (chain κ (ω s)).real B ∂(chain κ c₀) := by
        refine setIntegral_congr_ae (((hist n).le s) _ hA) ?_
        filter_upwards [h] with ω hω _
        refine hω.trans ?_
        rw [integral_indicator_one hS, ← map_measureReal_apply (TwoChoices.measurable_shift n s) hB,
          traj_map_shift]
        rfl

/-- **Strong Markov bound.** If every start in `S` gives the path event `B` probability at most `δ`, then
`ℙ(τ ≤ H, C_τ ∈ S, path after τ ∈ B) ≤ δ`. -/
theorem strong_markov_le (c₀ : Config n) (τ : (ℕ → Config n) → ℕ)
    (hτ : ∀ s, MeasurableSet[hist n s] {ω | τ ω = s}) (S : Set (Config n))
    {B : Set (ℕ → Config n)} (hB : MeasurableSet B) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ c ∈ S, (chain κ c).real B ≤ δ) (H : ℕ) :
    (chain κ c₀).real {ω | τ ω ≤ H ∧ ω (τ ω) ∈ S ∧ shift n (τ ω) ω ∈ B} ≤ δ := by
  set μ := chain κ c₀
  let A : ℕ → Set (ℕ → Config n) := fun s => {ω | τ ω = s} ∩ {ω | ω s ∈ S}
  have hA : ∀ s, MeasurableSet[hist n s] (A s) := fun s =>
    (hτ s).inter (TwoChoices.coord_mem_adapted n S s)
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
  have hint : ∀ s, Integrable (fun ω : ℕ → Config n => (chain κ (ω s)).real B) μ := fun s =>
    Integrable.of_bound (C := 1)
      ((Measurable.of_discrete (f := fun c : Config n => (chain κ c).real B)).comp
        (measurable_pi_apply s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hone : ∀ s, μ.real (A s ∩ shift n s ⁻¹' B) ≤ δ * μ.real (A s) := fun s => by
    rw [markov_set κ c₀ s (hA s) hB, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (hint s).integrableOn (integrable_const δ).integrableOn (hA' s) ?_
    rintro ω ⟨-, hω⟩
    exact hδ _ hω
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (H + 1))) A := by
    intro s _ t _ hst
    refine Set.disjoint_left.2 fun ω h1 h2 => hst ?_
    exact h1.1.symm.trans h2.1
  rw [hset]
  calc μ.real (⋃ s ∈ Finset.range (H + 1), A s ∩ shift n s ⁻¹' B)
      ≤ ∑ s ∈ Finset.range (H + 1), μ.real (A s ∩ shift n s ⁻¹' B) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.range (H + 1), δ * μ.real (A s) := Finset.sum_le_sum fun s _ => hone s
    _ = δ * μ.real (⋃ s ∈ Finset.range (H + 1), A s) := by
        rw [← Finset.mul_sum, measureReal_biUnion_finset hdisj fun s _ => hA' s]
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left measureReal_le_one hδ0
    _ = δ := mul_one δ

/-- **Restart at a hitting time.** If every start in `S` reaches `Good` within `h` rounds except with probability
`δ`, and `Big ⊆ S`, then `ℙ(no visit to Good by H + h) ≤ ℙ(no visit to Big by H) + δ`. -/
theorem restart_le (c₀ : Config n) {Big Good S : Set (Config n)} (hBig : Big ⊆ S) (H h : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ c ∈ S, (chain κ c).real {ω | ∀ k ≤ h, ω k ∉ Good} ≤ δ) :
    (chain κ c₀).real {ω | ∀ k ≤ H + h, ω k ∉ Good}
      ≤ (chain κ c₀).real {ω | ∀ k ≤ H, ω k ∉ Big} + δ := by
  classical
  have hex : ∀ ω : ℕ → Config n, ∃ k, ω k ∈ Big ∨ k = H + 1 := fun _ => ⟨H + 1, Or.inr rfl⟩
  let τ : (ℕ → Config n) → ℕ := fun ω => Nat.find (hex ω)
  have hτ : ∀ s, MeasurableSet[hist n s] {ω | τ ω = s} := fun s => by
    have hset : {ω | τ ω = s}
        = ({ω | ω s ∈ Big} ∪ {_ω | s = H + 1})
          ∩ ⋂ k, ⋂ (_ : k < s), ({ω | ω k ∈ Big} ∪ {_ω | k = H + 1})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_iInter,
        Set.mem_compl_iff]
      exact Nat.find_eq_iff (hex ω)
    rw [hset]
    exact ((TwoChoices.coord_mem_adapted n Big s).union (MeasurableSet.const _)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
        ((TwoChoices.coord_mem_adapted_le n Big hk.le).union (MeasurableSet.const _)).compl)
  have hB := TwoChoices.measurableSet_avoid n Good h
  have hsm := strong_markov_le κ c₀ τ hτ S hB hδ0 hδ H
  refine le_trans (measureReal_mono ?_)
    (le_trans (measureReal_union_le _ _) (add_le_add le_rfl hsm))
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω
  by_cases hbig : ∀ k ≤ H, ω k ∉ Big
  · exact Or.inl hbig
  · push Not at hbig
    obtain ⟨k, hkH, hk⟩ := hbig
    have hτk : Nat.find (hex ω) ≤ k := Nat.find_min' (hex ω) (Or.inl hk)
    have hτB : ω (Nat.find (hex ω)) ∈ Big := (Nat.find_spec (hex ω)).resolve_right (by omega)
    exact Or.inr ⟨show Nat.find (hex ω) ≤ H by omega, hBig hτB,
      fun j hj => hω _ (show Nat.find (hex ω) + j ≤ H + h by omega)⟩

/-- **Geometric tail.** If `ℙ_c(T > H) ≤ β` for every start `c`, then `ℙ_c(T > rH) ≤ β^r`. -/
theorem geometric_tail (G : Set (Config n)) (H : ℕ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ c, (chain κ c).real {ω | ∀ k ≤ H, ω k ∉ G} ≤ β) (r : ℕ) (c : Config n) :
    (chain κ c).real {ω | ∀ k ≤ r * H, ω k ∉ G} ≤ β ^ r := by
  induction r generalizing c with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ r ih =>
    set μ := chain κ c
    have hA := TwoChoices.avoid_adapted n G H
    have hB := TwoChoices.measurableSet_avoid n G (r * H)
    have hint : Integrable
        (fun ω : ℕ → Config n => (chain κ (ω H)).real {ω | ∀ k ≤ r * H, ω k ∉ G}) μ :=
      Integrable.of_bound (C := 1)
        ((Measurable.of_discrete (f := fun c : Config n => (chain κ c).real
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
      _ = ∫ ω in {ω | ∀ k ≤ H, ω k ∉ G}, (chain κ (ω H)).real {ω | ∀ k ≤ r * H, ω k ∉ G} ∂μ :=
          markov_set κ c H hA hB
      _ ≤ ∫ ω in {ω | ∀ k ≤ H, ω k ∉ G}, β ^ r ∂μ :=
          setIntegral_mono_on hint.integrableOn (integrable_const _).integrableOn
            ((hist n).le H _ hA) fun ω _ => ih (ω H)
      _ = β ^ r * μ.real {ω | ∀ k ≤ H, ω k ∉ G} := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ β ^ r * β := mul_le_mul_of_nonneg_left (hβ c) (pow_nonneg hβ0 r)
      _ = β ^ (r + 1) := (pow_succ β r).symm

/-! ### Supermartingales from one-round bounds -/

/-- **One-round bound to supermartingale.** If `F ≥ 0` and `∫ F dκ(c) ≤ F(c)` for every `c`, then
`t ↦ F(C_t)` is a supermartingale for the natural filtration. -/
theorem supermartingale_of_step {F : Config n → ℝ} (hF : ∀ c, ∫ z, F z ∂(κ c) ≤ F c) (c₀ : Config n) :
    Supermartingale (fun t ω => F (ω t)) (hist n) (chain κ c₀) := by
  refine supermartingale_nat (fun t => (TwoChoices.coord_adapted n F le_rfl).stronglyMeasurable)
    (fun t => TwoChoices.integrable_of_bdd (TwoChoices.coord_measurable n F t).stronglyMeasurable
      (fun ω => TwoChoices.abs_le_sum_abs F (ω t)) _) fun t => ?_
  filter_upwards [condExp_next κ c₀ F t] with ω hω
  rw [hω]
  exact hF (ω t)

/-- **Crossing bound.** If `F ≥ 0` and `∫ F dκ(c) ≤ F(c)` for every `c`, then for `ε > 0`,
`ℙ(F(C_t) ≥ ε for some t ≤ H) ≤ F(c₀)/ε`. -/
theorem crossing_of_step {F : Config n → ℝ} (hF0 : ∀ c, 0 ≤ F c)
    (hF : ∀ c, ∫ z, F z ∂(κ c) ≤ F c) (c₀ : Config n) {ε : ℝ} (hε : 0 < ε) (H : ℕ) :
    (chain κ c₀).real {ω | ∃ t ≤ H, ε ≤ F (ω t)} ≤ F c₀ / ε := by
  have h := ReportFacts.supermartingale_maximal (supermartingale_of_step κ hF c₀)
    (fun t ω => hF0 _) ε H
  have h0 : (chain κ c₀)[fun ω => F (ω 0)] = F c₀ := by
    rw [integral_congr_ae (g := fun _ => F c₀) (by
      filter_upwards [chain_start κ c₀] with ω hω; rw [hω])]
    simp
  rw [h0] at h
  rw [le_div_iff₀ hε, mul_comm]
  exact h

end ReportFacts.GChain

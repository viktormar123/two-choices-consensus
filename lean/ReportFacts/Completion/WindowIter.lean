import ReportFacts.Completion.Statements

/-!
# I3b: window iteration

If one window of `W` rounds contracts `F` by `ν` on the event "the chain stays in `A`", then `m` windows contract it
by `ν^m`. Induction on `m` with the Markov property at time `mW` (`markov_integral`, a function form of
`markov_set`).
-/

open MeasureTheory ProbabilityTheory

namespace ReportFacts.CompletionProof

open TwoChoices

/-- **Markov property, integral form.** For a bounded measurable path functional `g` and an event `A` of the
history up to `s`, `∫_A g(path after s) = ∫_A 𝔼_{C_s}[g]`. -/
lemma markov_integral (n : ℕ) [NeZero n] (c₀ : Config n) (s : ℕ) {A : Set (ℕ → Config n)}
    (hA : MeasurableSet[hist n s] A) (g : (ℕ → Config n) → ℝ) (hg : Measurable g) (K : ℝ)
    (hK : ∀ η, |g η| ≤ K) :
    ∫ ω in A, g (shift n s ω) ∂(chain n c₀) = ∫ ω in A, (∫ η, g η ∂(chain n (ω s))) ∂(chain n c₀) := by
  have hf : Integrable (fun ω => g (shift n s ω)) (chain n c₀) :=
    Integrable.of_bound (C := K) (hg.comp (measurable_shift n s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hK _)
  have h := Kernel.condExp_traj (X := fun _ => Config n) (κ := roundKernel n) (x₀ := fun _ => c₀)
    (Nat.zero_le s) hf
  rw [← setIntegral_condExp ((hist n).le s) hf hA]
  refine setIntegral_congr_ae (((hist n).le s) _ hA) ?_
  filter_upwards [h] with ω hω _
  refine hω.trans ?_
  rw [← integral_map (measurable_shift n s).aemeasurable hg.aestronglyMeasurable, traj_map_shift]
  rfl

/-- The stay event up to time `N`. -/
def stay (n : ℕ) (A : Set (Config n)) (N : ℕ) : Set (ℕ → Config n) := {ω | ∀ s ≤ N, ω s ∈ A}

lemma stay_hist (n : ℕ) (A : Set (Config n)) (N : ℕ) : MeasurableSet[hist n N] (stay n A N) := by
  have : stay n A N = ⋂ s, ⋂ (_ : s ≤ N), {ω : ℕ → Config n | ω s ∈ A} := by
    ext ω; simp [stay]
  rw [this]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun hs =>
    (hist n).mono hs _ (coord_mem_adapted n A s)

lemma stay_meas (n : ℕ) (A : Set (Config n)) (N : ℕ) : MeasurableSet (stay n A N) :=
  (hist n).le N _ (stay_hist n A N)

lemma stay_succ (n : ℕ) (A : Set (Config n)) (N W : ℕ) :
    stay n A (N + W) = stay n A N ∩ shift n N ⁻¹' stay n A W := by
  ext ω
  simp only [stay, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, shift]
  constructor
  · intro h
    exact ⟨fun s hs => h s (by omega), fun s hs => h (N + s) (by omega)⟩
  · rintro ⟨h1, h2⟩ s hs
    by_cases hsN : s ≤ N
    · exact h1 s hsN
    · have := h2 (s - N) (by omega)
      rwa [show N + (s - N) = s by omega] at this

theorem windowIter_proved : WindowIter_stmt := by
  intro n _ A F W ν hν hF hone c₀ m
  set μ := chain n c₀
  have hFb : ∀ z, F z ≤ ∑ y, F y := fun z =>
    Finset.single_le_sum (f := F) (fun y _ => hF y) (Finset.mem_univ z)
  -- rewrite all integrals as set integrals over `stay`
  have hconv : ∀ (c : Config n) (N : ℕ),
      ∫ ω, {ω : ℕ → Config n | ∀ s ≤ N, ω s ∈ A}.indicator (fun ω => F (ω N)) ω ∂(chain n c)
        = ∫ ω in stay n A N, F (ω N) ∂(chain n c) := fun c N =>
    integral_indicator (stay_meas n A N)
  rw [hconv]
  have hintF : ∀ N, Integrable (fun ω : ℕ → Config n => F (ω N)) μ := fun N =>
    Integrable.of_bound (C := ∑ y, F y) (coord_measurable n F N).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hF _)]; exact hFb _)
  induction m with
  | zero =>
    simp only [zero_mul, pow_zero, one_mul]
    calc ∫ ω in stay n A 0, F (ω 0) ∂μ ≤ ∫ ω, F (ω 0) ∂μ :=
          setIntegral_le_integral (hintF 0) (Filter.Eventually.of_forall fun ω => hF _)
      _ = ∫ ω, F c₀ ∂μ := integral_congr_ae ((chain_start n c₀).mono fun ω h => by simp [h])
      _ = F c₀ := by simp
  | succ m ih =>
    set N := m * W
    have hNW : (m + 1) * W = N + W := by ring
    rw [hNW, stay_succ]
    let g : (ℕ → Config n) → ℝ := (stay n A W).indicator fun η => F (η W)
    have hg : Measurable g := (coord_measurable n F W).indicator (stay_meas n A W)
    have hgK : ∀ η, |g η| ≤ ∑ y, F y := fun η => by
      simp only [g, Set.indicator]
      split_ifs
      · rw [abs_of_nonneg (hF _)]; exact hFb _
      · simp only [abs_zero]; exact Finset.sum_nonneg fun y _ => hF y
    have hrw : ∫ ω in stay n A N ∩ shift n N ⁻¹' stay n A W, F (ω (N + W)) ∂μ
        = ∫ ω in stay n A N, g (shift n N ω) ∂μ := by
      rw [← integral_indicator ((stay_meas n A N).inter (measurable_shift n N (stay_meas n A W))),
        ← integral_indicator (stay_meas n A N)]
      congr 1
      funext ω
      simp only [Set.indicator, Set.mem_inter_iff, Set.mem_preimage, g, shift]
      split_ifs <;> simp_all
    rw [hrw, markov_integral n c₀ N (stay_hist n A N) g hg _ hgK]
    have hG : ∀ ω ∈ stay n A N, ∫ η, g η ∂(chain n (ω N)) ≤ ν * F (ω N) := by
      intro ω hω
      exact hone (ω N) (hω N le_rfl)
    have hGint : Integrable (fun ω : ℕ → Config n => ∫ η, g η ∂(chain n (ω N))) μ := by
      refine Integrable.of_bound (C := ∑ y, F y)
        ((Measurable.of_discrete (f := fun c : Config n => ∫ η, g η ∂(chain n c))).comp
          (measurable_pi_apply N)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ η, |g η| ∂(chain n (ω N)) ≤ ∫ η, (∑ y, F y) ∂(chain n (ω N)) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall hgK)
        _ = ∑ y, F y := by simp
    calc ∫ ω in stay n A N, (∫ η, g η ∂(chain n (ω N))) ∂μ
        ≤ ∫ ω in stay n A N, ν * F (ω N) ∂μ :=
          setIntegral_mono_on hGint.integrableOn ((hintF N).const_mul ν).integrableOn
            (stay_meas n A N) hG
      _ = ν * ∫ ω in stay n A N, F (ω N) ∂μ := integral_const_mul _ _
      _ ≤ ν * (ν ^ m * F c₀) := mul_le_mul_of_nonneg_left ih hν
      _ = ν ^ (m + 1) * F c₀ := by ring

end ReportFacts.CompletionProof

import ReportFacts.LowerBound

/-!
# The 2-Choices dynamics

Model of the report (Section `sec:intro`, paragraph "Model"): there are `n` agents. In each round every
agent independently samples two agents uniformly at random, with replacement and possibly itself. If
the two samples hold the same opinion, the agent adopts it; otherwise it keeps its own. All agents update
at once.

* `update c σ` is one round from configuration `c` with samples `σ`.
* `sampleLaw n` is the law of the samples: independent uniform pairs, one for each agent.
* `step_phi_le` is the one-round estimate behind Lemma `lem:comparison`:
  `𝔼[φ(N_i after one round)] ≤ φ(N_i)·e^{s/n}`.
* `chain n c₀` is the law of the whole trajectory from `c₀`, built with Ionescu-Tulcea (`Kernel.traj`).
  `chain_phi_step` lifts `step_phi_le` to a conditional expectation given the history.
* `lower_bound_twoChoices` and `consensus_slow_twoChoices` are Theorem `thm:lower` for the chain.
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts.TwoChoices

variable (n : ℕ) [NeZero n]

/-- A configuration assigns an opinion (a label in `Fin n`) to every agent. -/
abbrev Config := Fin n → Fin n

/-- The samples of one round: each agent draws an ordered pair of agents. -/
abbrev Samples := Fin n → Fin n × Fin n

/-- One synchronous round of 2-Choices. -/
def update (c : Config n) (σ : Samples n) : Config n :=
  fun v => if c (σ v).1 = c (σ v).2 then c (σ v).1 else c v

/-- The uniform law on ordered pairs of agents. -/
noncomputable def pairLaw : Measure (Fin n × Fin n) := uniformOn Set.univ

instance : IsProbabilityMeasure (pairLaw n) := by unfold pairLaw; infer_instance

/-- Independent uniform pairs, one for each agent. -/
noncomputable def sampleLaw : Measure (Samples n) := Measure.pi fun _ => pairLaw n

instance : IsProbabilityMeasure (sampleLaw n) := by unfold sampleLaw; infer_instance

/-- The number of holders of opinion `i`. -/
def size (i : Fin n) (c : Config n) : ℕ := (Finset.univ.filter fun v => c v = i).card

omit [NeZero n] in
lemma size_le (i : Fin n) (c : Config n) : size n i c ≤ n := by
  unfold size
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The newcomers of a round: agents outside group `i` whose two samples both hold `i`. -/
def newcomers (i : Fin n) (c : Config n) (σ : Samples n) : ℕ :=
  (Finset.univ.filter fun v => c v ≠ i ∧ c (σ v).1 = i ∧ c (σ v).2 = i).card

omit [NeZero n] in
/-- Ignoring losses: after a round, group `i` has at most `N_i + Γ` holders. -/
lemma size_update_le (i : Fin n) (c : Config n) (σ : Samples n) :
    size n i (update n c σ) ≤ size n i c + newcomers n i c σ := by
  unfold size newcomers
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro v hv
  have hv' : update n c σ v = i := (Finset.mem_filter.1 hv).2
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  unfold update at hv'
  by_cases h : c (σ v).1 = c (σ v).2
  · simp only [h, ite_true] at hv'
    by_cases hc : c v = i
    · exact Or.inl ⟨Finset.mem_univ _, hc⟩
    · exact Or.inr ⟨Finset.mem_univ _, hc, h ▸ hv', hv'⟩
  · simp only [h, ite_false] at hv'
    exact Or.inl ⟨Finset.mem_univ _, hv'⟩

omit [NeZero n] in
/-- If nobody holds `i`, nobody can join `i`. -/
lemma newcomers_of_size_zero (i : Fin n) (c : Config n) (σ : Samples n) (h : size n i c = 0) :
    newcomers n i c σ = 0 := by
  unfold size at h
  unfold newcomers
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h ⊢
  intro v _ hv
  exact h (Finset.mem_univ _) hv.2.1

/-- The chance that both samples of one agent hold `i` is `(j/n)²`. -/
lemma integral_pair (i : Fin n) (c : Config n) (x y : ℝ) :
    ∫ p, (if c p.1 = i ∧ c p.2 = i then x else y) ∂(pairLaw n)
      = ((size n i c : ℝ) / n) ^ 2 * x + (1 - ((size n i c : ℝ) / n) ^ 2) * y := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hsing : ∀ p : Fin n × Fin n, (pairLaw n).real {p} = 1 / ((n : ℝ) * n) := by
    intro p
    rw [measureReal_def, pairLaw, uniformOn_univ, Measure.count_singleton]
    simp [ENNReal.toReal_inv]
  rw [integral_fintype (hf := Integrable.of_finite)]
  simp only [hsing, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun p : Fin n × Fin n => c p.1 = i ∧ c p.2 = i).card
      = size n i c * size n i c := by
    rw [show (Finset.univ.filter fun p : Fin n × Fin n => c p.1 = i ∧ c p.2 = i)
        = (Finset.univ.filter fun v => c v = i) ×ˢ (Finset.univ.filter fun v => c v = i) by
      ext p; simp, Finset.card_product]
    rfl
  have hcard' : (Finset.univ.filter fun p : Fin n × Fin n => ¬(c p.1 = i ∧ c p.2 = i)).card
      = n * n - size n i c * size n i c := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hcard]
    simp
  have hle : size n i c * size n i c ≤ n * n := Nat.mul_le_mul (size_le n i c) (size_le n i c)
  rw [hcard, hcard', Nat.cast_sub hle]
  push_cast
  field_simp

/-- **One round of Lemma `lem:comparison`.** For every configuration `c`, opinion `i`, `k` and `s ≥ 0`,
`𝔼[φ(N_i(update c σ))] ≤ φ(N_i(c))·e^{s/n}` over the uniform samples `σ`. -/
theorem step_phi_le (i : Fin n) (c : Config n) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ σ, phi k s (size n i (update n c σ)) ∂(sampleLaw n)
      ≤ phi k s (size n i c) * exp (s / n) := by
  set j := size n i c with hj
  set a : ℝ := s / (j : ℝ) ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  -- Pointwise: `φ(N') ≤ φ(j)·(1+a)^Γ`.
  have hpt : ∀ σ, phi k s (size n i (update n c σ)) ≤ phi k s j * (1 + a) ^ newcomers n i c σ := by
    intro σ
    have h1 := phi_mono k hs (size_update_le n i c σ)
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · have hΓ := newcomers_of_size_zero n i c σ hj0
      rw [hΓ] at h1 ⊢
      simpa using h1
    · exact h1.trans (phi_add_le k hs hjpos _)
  -- `(1+a)^Γ` is a product of one factor for each agent.
  set g : Fin n → Fin n × Fin n → ℝ :=
    fun v p => if c v ≠ i ∧ c p.1 = i ∧ c p.2 = i then 1 + a else 1 with hg
  have hprod : ∀ σ, (1 + a) ^ newcomers n i c σ = ∏ v, g v (σ v) := by
    intro σ
    rw [hg, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  have hint : ∫ σ, ∏ v, g v (σ v) ∂(sampleLaw n) = (1 + ((j : ℝ) / n) ^ 2 * a) ^ (n - j) := by
    rw [sampleLaw, integral_fintype_prod_eq_prod]
    have hfac : ∀ v, ∫ p, g v p ∂(pairLaw n) = if c v ≠ i then 1 + ((j : ℝ) / n) ^ 2 * a else 1 := by
      intro v
      by_cases hv : c v = i
      · simp [hg, hv]
      · have : (fun p : Fin n × Fin n => g v p) =
            fun p => if c p.1 = i ∧ c p.2 = i then 1 + a else 1 := by
          funext p; simp [hg, hv]
        rw [this, integral_pair]
        simp only [ne_eq, hv, not_false_eq_true, ite_true]
        ring
    simp_rw [hfac]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun v : Fin n => c v = i)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    simp only [ne_eq]
    rw [hj, size]
    omega
  have hintegrable : ∀ f : Samples n → ℝ, Integrable f (sampleLaw n) := fun f => Integrable.of_finite
  calc ∫ σ, phi k s (size n i (update n c σ)) ∂(sampleLaw n)
      ≤ ∫ σ, phi k s j * ∏ v, g v (σ v) ∂(sampleLaw n) :=
        integral_mono (hintegrable _) (hintegrable _) fun σ => by rw [← hprod]; exact hpt σ
    _ = phi k s j * (1 + ((j : ℝ) / n) ^ 2 * a) ^ (n - j) := by rw [integral_const_mul, hint]
    _ ≤ phi k s j * exp (s / n) := by
        refine mul_le_mul_of_nonneg_left ?_ (phi_pos k hs j).le
        rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · rw [hj0]; simp only [Nat.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, zero_mul, add_zero, one_pow]
          exact one_le_exp (by positivity)
        · exact comparison_step hjpos (size_le n i c) hs

/-! ### The chain -/

/-- One round as a Markov kernel on configurations. -/
noncomputable def stepKernel : Kernel (Config n) (Config n) where
  toFun c := (sampleLaw n).map (update n c)
  measurable' := Measurable.of_discrete

instance : IsMarkovKernel (stepKernel n) :=
  ⟨fun c => (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete (f := update n c)).aemeasurable).2 inferInstance⟩

/-- Round `t + 1` given the history up to time `t`: it depends only on the configuration at time `t`. -/
noncomputable def roundKernel (t : ℕ) : Kernel (Π _ : Finset.Iic t, Config n) (Config n) :=
  (stepKernel n).comap (fun x => x ⟨t, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

instance (t : ℕ) : IsMarkovKernel (roundKernel n t) := by unfold roundKernel; infer_instance

/-- The law of the 2-Choices trajectory `(C_t)_{t ≥ 0}` started from the configuration `c₀`
(Ionescu-Tulcea). -/
noncomputable def chain (c₀ : Config n) : Measure (ℕ → Config n) :=
  Kernel.traj (X := fun _ => Config n) (roundKernel n) 0 (fun _ => c₀)

instance (c₀ : Config n) : IsProbabilityMeasure (chain n c₀) := by unfold chain; infer_instance

/-- The natural filtration of the chain: `𝓕_t` is generated by `C_0, …, C_t`. -/
noncomputable abbrev hist : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Config n)) :=
  Filtration.piLE

/-- The chain starts at `c₀`. -/
lemma chain_start (c₀ : Config n) : ∀ᵐ ω ∂(chain n c₀), ω 0 = c₀ := by
  have hmap : (chain n c₀).map (Preorder.frestrictLe 0) = Measure.dirac (fun _ => c₀) := by
    rw [chain, ← Kernel.map_apply _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe_of_le le_rfl, Kernel.deterministic_apply]
    rfl
  have h : ∀ᵐ x ∂(chain n c₀).map (Preorder.frestrictLe 0),
      x ⟨0, Finset.mem_Iic.2 le_rfl⟩ = c₀ := by
    rw [hmap, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  exact ae_of_ae_map (Preorder.measurable_frestrictLe 0).aemeasurable h

omit [NeZero n] in
/-- The size of group `i` at time `t` is `𝓕_t`-measurable. -/
lemma size_adapted (i : Fin n) (t : ℕ) : Measurable[hist n t] fun ω : ℕ → Config n => size n i (ω t) := by
  have hcomp : (fun ω : ℕ → Config n => size n i (ω t))
      = (fun x : Π _ : Finset.Iic t, Config n => size n i (x ⟨t, Finset.mem_Iic.2 le_rfl⟩))
        ∘ Preorder.frestrictLe t := rfl
  rw [hcomp, hist, Filtration.piLE_eq_comap_frestrictLe]
  exact Measurable.of_discrete.comp (comap_measurable _)

/-- **The one-step `φ`-growth property of 2-Choices.** Given the history up to time `t`, the expected
`φ(N_i(t+1))` is at most `φ(N_i(t))·e^{s/n}`. This is the hypothesis of `growth_bound_of_phi`. -/
theorem chain_phi_step (c₀ : Config n) (i : Fin n) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (t : ℕ) :
    (chain n c₀)[fun ω => phi k s (size n i (ω (t + 1))) | hist n t]
      ≤ᵐ[chain n c₀] fun ω => phi k s (size n i (ω t)) * exp (s / n) := by
  set F : Config n → ℝ := fun z => phi k s (size n i z) with hF
  have hint : Integrable (fun ω : ℕ → Config n => F (ω (t + 1))) (chain n c₀) := by
    refine Integrable.of_bound (C := phi k s n) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((Measurable.of_discrete (f := F)).comp
        (measurable_pi_apply (X := fun _ : ℕ => Config n) (t + 1))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (phi_pos k hs _).le]
      exact phi_mono k hs (size_le n i _)
  have h := Kernel.condExp_traj (X := fun _ => Config n) (κ := roundKernel n) (x₀ := fun _ => c₀) (Nat.zero_le t) hint
  filter_upwards [h] with ω hω
  refine (Eq.le hω).trans ?_
  have hmeas : Measurable fun y : ℕ → Config n => y (t + 1) := measurable_pi_apply _
  have h1 : ∫ y, F (y (t + 1)) ∂(Kernel.traj (roundKernel n) t (Preorder.frestrictLe t ω))
      = ∫ z, F z ∂(roundKernel n t (Preorder.frestrictLe t ω)) := by
    rw [← integral_map hmeas.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      ← Kernel.map_apply _ hmeas, Kernel.map_traj_succ_self]
  have h2 : ∫ z, F z ∂(roundKernel n t (Preorder.frestrictLe t ω))
      = ∫ σ, F (update n (ω t) σ) ∂(sampleLaw n) := by
    show ∫ z, F z ∂((sampleLaw n).map (update n (ω t))) = _
    rw [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [h1, h2]
  exact step_phi_le n i (ω t) k hs

end ReportFacts.TwoChoices

namespace ReportFacts

open TwoChoices

/-- **Theorem `thm:lower` for 2-Choices, explicit form.** For `c, δ > 0` there are `η > 0` and `n₀` such
that for `n ≥ n₀`, every target `log n ≤ L ≤ n`, every horizon `H ≤ c·n/log n`, every start `c₀` and
every set `I` of opinions with at most `η·log n` initial holders each, the probability that one of them
reaches `L` holders within `H` rounds is at most `n^{1 - π²/(4c) + π² log n/(4c²L) + δ}`. -/
theorem lower_bound_twoChoices {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ (L H : ℕ), log n ≤ L → L ≤ n →
      (H : ℝ) ≤ c * n / log n → ∀ (c₀ : Config n) (I : Finset (Fin n)),
        (∀ i ∈ I, (size n i c₀ : ℝ) ≤ η * log n) →
        (chain n c₀).real {ω | ∃ i ∈ I, ∃ t ≤ H, L ≤ size n i (ω t)}
          ≤ (n : ℝ) ^ (1 - π ^ 2 / (4 * c) + π ^ 2 * log n / (4 * c ^ 2 * L) + δ) := by
  obtain ⟨η, hη, n₀, h⟩ := lower_bound hc hδ
  refine ⟨η, hη, n₀, fun n hn _ L H hL hLn hH c₀ I hI => ?_⟩
  have hcard : I.card ≤ n := (Finset.card_le_univ I).trans (by simp)
  have hstart : ∀ i, ∀ᵐ ω ∂(chain n c₀), size n i (ω 0) = size n i c₀ := fun i => by
    filter_upwards [chain_start n c₀] with ω hω
    rw [hω]
  exact h n hn L H hL hLn hH (chain n c₀) (hist n) I hcard (fun i => size n i c₀)
    (fun i t ω => size n i (ω t)) hI (fun i t => size_adapted n i t)
    (fun i t ω => size_le n i (ω t)) hstart (fun i t s hs => chain_phi_step n c₀ i (size n i c₀) hs t)

/-- **Consensus is slow from small groups (Theorem `thm:lower`, "in particular").** If every opinion starts
with at most `η·log n` holders, the probability of consensus within `H ≤ c·n/log n` rounds is at most
`n^{1 - π²/(4c) + π² log n/(4c²n) + δ}`. For `c < π²/4` and small `δ`, this tends to `0`. -/
theorem consensus_slow_twoChoices {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ H : ℕ, (H : ℝ) ≤ c * n / log n →
      ∀ c₀ : Config n, (∀ i, (size n i c₀ : ℝ) ≤ η * log n) →
        (chain n c₀).real {ω | ∃ t ≤ H, ∃ i, size n i (ω t) = n}
          ≤ (n : ℝ) ^ (1 - π ^ 2 / (4 * c) + π ^ 2 * log n / (4 * c ^ 2 * n) + δ) := by
  obtain ⟨η, hη, n₀, h⟩ := lower_bound_twoChoices hc hδ
  refine ⟨η, hη, n₀, fun n hn _ H hH c₀ hc₀ => ?_⟩
  have hlog : log n ≤ (n : ℝ) := (log_le_sub_one_of_pos (by exact_mod_cast Nat.pos_of_neZero n)).trans
    (by linarith)
  refine le_trans (measureReal_mono ?_) (h n hn n H hlog le_rfl hH c₀ Finset.univ fun i _ => hc₀ i)
  rintro ω ⟨t, ht, i, hi⟩
  exact ⟨i, Finset.mem_univ _, t, ht, hi.ge⟩

end ReportFacts

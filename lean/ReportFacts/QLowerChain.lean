import ReportFacts.TwoChoices
import ReportFacts.QLower
import ReportFacts.Constants

/-!
# The `q`-sample chain and its growth step (Proposition `prop:qlower`)

Model of the report (Section `sec:qlower`): fix an integer `q ≥ 2`. In each round every agent samples `q`
agents uniformly at random, with replacement and possibly itself, and adopts their opinion if all `q` samples
agree. Otherwise it keeps its own. All agents update at once. For `q = 2` this is 2-Choices.

This file mirrors `TwoChoices.lean` with `q` samples in place of two.

* `QSample.update c σ` is one round from configuration `c` with samples `σ`.
* `QSample.sampleLaw n q` is the law of the samples: independent uniform `q`-tuples, one for each agent.
* `QSample.step_phiq_le` is the one-round estimate of the proof of Proposition `prop:qlower`:
  `𝔼[φ(N_i after one round)] ≤ φ(N_i)·e^{s/n^{q-1}}`, with `φ(j) = ∏_{r=k}^{j-1}(1 + s/r^q)`.
* `QSample.chain n q c₀` is the law of the trajectory (Ionescu-Tulcea), and `QSample.chain_phiq_step` lifts
  the one-round estimate to a conditional expectation given the history.
* `growthq_bound_union`: the supermartingale `e^{-st/n^{q-1}}·φ(N_i(t))` and the maximal inequality give
  `ℙ(some opinion of I reaches L holders within H rounds) ≤ e^{sH/n^{q-1}}·∑_i ∏_{r=k_i}^{L-1}(1+s/r^q)⁻¹`.
* `qlower_explicit`: Proposition `prop:qlower` for the chain, explicit form: with at most `η·log n` initial
  holders per opinion and `H ≤ c·(n/log n)^{q-1}`, `ℙ(consensus within H rounds) ≤ n^{1-(𝒞_q/c)^{1/(q-1)}+δ}`.
  The product is bounded by `qlaplace_prod` and the optimum by `qlower_exponent` (`QLower.lean`).
* `qlower`: Proposition `prop:qlower` as stated: largest initial group `o(log n)` and `c < 𝒞_q` give
  `ℙ(T ≤ c·(n/log n)^{q-1}) → 0`.
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts

/-! ### The potential `φ` for samples of size `q` -/

/-- `φ(j) = ∏_{k ≤ r < j} (1 + s/r^q)`. -/
noncomputable def phiq (q k : ℕ) (s : ℝ) (j : ℕ) : ℝ := ∏ r ∈ Finset.Ico k j, (1 + s / (r : ℝ) ^ q)

lemma phiq_pos (q k : ℕ) {s : ℝ} (hs : 0 ≤ s) (j : ℕ) : 0 < phiq q k s j :=
  Finset.prod_pos fun r _ => by positivity

lemma phiq_self (q k : ℕ) (s : ℝ) : phiq q k s k = 1 := by simp [phiq]

lemma phiq_succ (q k : ℕ) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    phiq q k s i ≤ phiq q k s (i + 1) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ i → phiq q k s (i + 1) ≤ phiq q k s i * (1 + s / (j : ℝ) ^ q) := by
  by_cases hki : k ≤ i
  · have hrec : phiq q k s (i + 1) = phiq q k s i * (1 + s / (i : ℝ) ^ q) := by
      simp only [phiq]; rw [Finset.prod_Ico_succ_top hki]
    have hφ := (phiq_pos q k hs i).le
    refine ⟨?_, fun j hj hji => ?_⟩
    · rw [hrec]
      have : 1 ≤ 1 + s / (i : ℝ) ^ q := by
        have : 0 ≤ s / (i : ℝ) ^ q := by positivity
        linarith
      exact le_mul_of_one_le_right hφ this
    · rw [hrec]
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      have hji' : (j : ℝ) ≤ i := by exact_mod_cast hji
      have : s / (i : ℝ) ^ q ≤ s / (j : ℝ) ^ q := by gcongr
      exact mul_le_mul_of_nonneg_left (by linarith) hφ
  · have h1 : phiq q k s (i + 1) = 1 := by
      simp only [phiq]; rw [Finset.Ico_eq_empty_of_le (by omega), Finset.prod_empty]
    have h2 : phiq q k s i = 1 := by
      simp only [phiq]; rw [Finset.Ico_eq_empty_of_le (by omega), Finset.prod_empty]
    refine ⟨by rw [h1, h2], fun j _ _ => ?_⟩
    rw [h1, h2, one_mul]
    have : 0 ≤ s / (j : ℝ) ^ q := by positivity
    linarith

lemma phiq_mono (q k : ℕ) {s : ℝ} (hs : 0 ≤ s) : Monotone (phiq q k s) :=
  monotone_nat_of_le_succ fun i => (phiq_succ q k hs i).1

/-- `φ(j + g) ≤ φ(j)·(1 + s/j^q)^g` for `j ≥ 1`. -/
lemma phiq_add_le (q k : ℕ) {s : ℝ} (hs : 0 ≤ s) {j : ℕ} (hj : 1 ≤ j) (g : ℕ) :
    phiq q k s (j + g) ≤ phiq q k s j * (1 + s / (j : ℝ) ^ q) ^ g := by
  induction g with
  | zero => simp
  | succ g ih =>
    have h := (phiq_succ q k hs (j + g)).2 j hj (Nat.le_add_right j g)
    have hpos : 0 ≤ 1 + s / (j : ℝ) ^ q := by positivity
    calc phiq q k s (j + (g + 1)) = phiq q k s (j + g + 1) := by rw [Nat.add_assoc]
      _ ≤ phiq q k s (j + g) * (1 + s / (j : ℝ) ^ q) := h
      _ ≤ phiq q k s j * (1 + s / (j : ℝ) ^ q) ^ g * (1 + s / (j : ℝ) ^ q) :=
          mul_le_mul_of_nonneg_right ih hpos
      _ = phiq q k s j * (1 + s / (j : ℝ) ^ q) ^ (g + 1) := by ring

/-- The rent of one round: for `1 ≤ j ≤ n`, `q ≥ 1` and `s ≥ 0`,
`(1 + (j/n)^q·(s/j^q))^{n-j} ≤ e^{s/n^{q-1}}`. -/
theorem comparison_step_q {n j q : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) (hjn : j ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    (1 + ((j : ℝ) / n) ^ q * (s / (j : ℝ) ^ q)) ^ (n - j) ≤ exp (s / (n : ℝ) ^ (q - 1)) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hj hjn)
  have heq : ((j : ℝ) / n) ^ q * (s / (j : ℝ) ^ q) = s / (n : ℝ) ^ q := by
    rw [div_pow]; field_simp
  rw [heq]
  calc (1 + s / (n : ℝ) ^ q) ^ (n - j) ≤ exp (s / (n : ℝ) ^ q) ^ (n - j) :=
        pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (s / (n : ℝ) ^ q)]) _
    _ = exp (((n - j : ℕ) : ℝ) * (s / (n : ℝ) ^ q)) := by rw [← exp_nat_mul]
    _ ≤ exp (s / (n : ℝ) ^ (q - 1)) := by
        apply exp_le_exp.mpr
        have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
        have hpow : (n : ℝ) ^ q = n * (n : ℝ) ^ (q - 1) := by
          rw [← pow_succ']; congr 1; omega
        calc ((n - j : ℕ) : ℝ) * (s / (n : ℝ) ^ q) ≤ n * (s / (n : ℝ) ^ q) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = s / (n : ℝ) ^ (q - 1) := by rw [hpow]; field_simp

/-! ### The growth bound with rent `ρ` per round -/

section Growth

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m0}

/-- **Proof of Proposition `prop:qlower`, the supermartingale step.** If
`𝔼[φ(N_{t+1}) | 𝓕_t] ≤ φ(N_t)·e^{ρ}` with `ρ ≥ 0`, and `N_0 = k` almost surely, then
`e^{-ρt}·φ(N_t)` is a supermartingale, and optional stopping (the maximal inequality) gives
`ℙ(N_t ≥ L for some t ≤ H) ≤ e^{ρH}·∏_{r=k}^{L-1}(1 + s/r^q)⁻¹`. -/
theorem growthq_bound_of_phi {q n k L H : ℕ} {s ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (N : ℕ → Ω → ℕ) (hadapt : ∀ t, Measurable[𝒢 t] (N t)) (hbound : ∀ t ω, N t ω ≤ n)
    (hstart : ∀ᵐ ω ∂μ, N 0 ω = k)
    (hstep : ∀ t, μ[fun ω => phiq q k s (N (t + 1) ω) | 𝒢 t]
      ≤ᵐ[μ] fun ω => phiq q k s (N t ω) * exp ρ) :
    μ.real {ω | ∃ t ≤ H, L ≤ N t ω}
      ≤ exp (ρ * H) * ∏ r ∈ Finset.Ico k L, (1 + s / (r : ℝ) ^ q)⁻¹ := by
  set X : ℕ → Ω → ℝ := fun t ω => exp (-(ρ * t)) * phiq q k s (N t ω) with hX
  have hXmeas : ∀ t, StronglyMeasurable[𝒢 t] (X t) := fun t =>
    (measurable_const.mul ((Measurable.of_discrete (f := phiq q k s)).comp (hadapt t))).stronglyMeasurable
  have hXnn : ∀ t ω, 0 ≤ X t ω := fun t ω => mul_nonneg (exp_pos _).le (phiq_pos q k hs _).le
  have hXint : ∀ t, Integrable (X t) μ := fun t => by
    refine Integrable.of_bound ((hXmeas t).mono (𝒢.le t)).aestronglyMeasurable (phiq q k s n)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hXnn t ω)]
    calc X t ω ≤ 1 * phiq q k s (N t ω) := by
          simp only [hX]
          exact mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (by
            have : 0 ≤ ρ * t := by positivity
            linarith)) (phiq_pos q k hs _).le
      _ ≤ phiq q k s n := by rw [one_mul]; exact phiq_mono q k hs (hbound t ω)
  have hsuper : Supermartingale X 𝒢 μ := by
    refine supermartingale_nat hXmeas hXint fun t => ?_
    have hsmul : X (t + 1) = exp (-(ρ * (t + 1 : ℕ))) • fun ω => phiq q k s (N (t + 1) ω) := by
      funext ω; simp [hX]
    rw [hsmul]
    filter_upwards [condExp_smul (μ := μ) (exp (-(ρ * (t + 1 : ℕ))))
      (fun ω => phiq q k s (N (t + 1) ω)) (𝒢 t), hstep t] with ω h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul]
    calc exp (-(ρ * (t + 1 : ℕ))) * μ[fun ω => phiq q k s (N (t + 1) ω) | 𝒢 t] ω
        ≤ exp (-(ρ * (t + 1 : ℕ))) * (phiq q k s (N t ω) * exp ρ) :=
          mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = X t ω := by
          simp only [hX]
          rw [mul_comm (phiq q k s (N t ω)), ← mul_assoc, ← exp_add]
          congr 2
          push_cast
          ring
  set ε := exp (-(ρ * H)) * phiq q k s L with hε
  have hεpos : 0 < ε := mul_pos (exp_pos _) (phiq_pos q k hs L)
  have hmax := supermartingale_maximal hsuper hXnn ε H
  have hX0 : μ[X 0] = 1 := by
    rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (by
      filter_upwards [hstart] with ω hω
      simp [hX, hω, phiq_self])]
    simp
  rw [hX0] at hmax
  have hsub : {ω | ∃ t ≤ H, L ≤ N t ω} ⊆ {ω | ∃ t ≤ H, ε ≤ X t ω} := by
    rintro ω ⟨t, ht, hL⟩
    refine ⟨t, ht, ?_⟩
    simp only [hε, hX]
    apply mul_le_mul _ (phiq_mono q k hs hL) (phiq_pos q k hs L).le (exp_pos _).le
    apply exp_le_exp.mpr
    have : (t : ℝ) ≤ H := by exact_mod_cast ht
    have : ρ * t ≤ ρ * H := mul_le_mul_of_nonneg_left this hρ
    linarith
  have hP : μ.real {ω | ∃ t ≤ H, L ≤ N t ω} ≤ 1 / ε := by
    rw [le_div_iff₀ hεpos, mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hεpos.le) hmax
  calc μ.real {ω | ∃ t ≤ H, L ≤ N t ω} ≤ 1 / ε := hP
    _ = exp (ρ * H) * ∏ r ∈ Finset.Ico k L, (1 + s / (r : ℝ) ^ q)⁻¹ := by
        rw [hε, phiq, Finset.prod_inv_distrib, one_div, mul_inv, ← exp_neg, neg_neg]

/-- The same for several opinions, by a union bound. No independence between opinions is needed. -/
theorem growthq_bound_union {ι : Type*} (I : Finset ι) {q n L H : ℕ} {s ρ : ℝ}
    (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (k : ι → ℕ) (N : ι → ℕ → Ω → ℕ)
    (hadapt : ∀ i t, Measurable[𝒢 t] (N i t)) (hbound : ∀ i t ω, N i t ω ≤ n)
    (hstart : ∀ i, ∀ᵐ ω ∂μ, N i 0 ω = k i)
    (hstep : ∀ i t, μ[fun ω => phiq q (k i) s (N i (t + 1) ω) | 𝒢 t]
      ≤ᵐ[μ] fun ω => phiq q (k i) s (N i t ω) * exp ρ) :
    μ.real {ω | ∃ i ∈ I, ∃ t ≤ H, L ≤ N i t ω}
      ≤ exp (ρ * H) * ∑ i ∈ I, ∏ r ∈ Finset.Ico (k i) L, (1 + s / (r : ℝ) ^ q)⁻¹ := by
  have hset : {ω | ∃ i ∈ I, ∃ t ≤ H, L ≤ N i t ω} = ⋃ i ∈ I, {ω | ∃ t ≤ H, L ≤ N i t ω} := by
    ext ω; simp
  rw [hset, Finset.mul_sum]
  refine (measureReal_biUnion_finset_le I _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact growthq_bound_of_phi hs hρ (N i) (hadapt i) (hbound i) (hstart i) (hstep i)

end Growth

/-! ### The `q`-sample model -/

namespace QSample

variable (n q : ℕ) [NeZero n] [NeZero q]

/-- A configuration assigns an opinion (a label in `Fin n`) to every agent. -/
abbrev Config := Fin n → Fin n

/-- The samples of one round: each agent draws an ordered `q`-tuple of agents. -/
abbrev Samples := Fin n → Fin q → Fin n

/-- One synchronous round of the `q`-sample rule: an agent adopts the opinion of its `q` samples if they
all agree, and otherwise keeps its own. -/
def update (c : Config n) (σ : Samples n q) : Config n :=
  fun v => if ∀ a, c (σ v a) = c (σ v 0) then c (σ v 0) else c v

/-- The uniform law on ordered `q`-tuples of agents (with replacement). -/
noncomputable def tupleLaw : Measure (Fin q → Fin n) := uniformOn Set.univ

instance : IsProbabilityMeasure (tupleLaw n q) := by unfold tupleLaw; infer_instance

/-- Independent uniform `q`-tuples, one for each agent. -/
noncomputable def sampleLaw : Measure (Samples n q) := Measure.pi fun _ => tupleLaw n q

instance : IsProbabilityMeasure (sampleLaw n q) := by unfold sampleLaw; infer_instance

/-- The number of holders of opinion `i`. -/
abbrev size (i : Fin n) (c : Config n) : ℕ := TwoChoices.size n i c

/-- The newcomers of a round: agents outside group `i` whose `q` samples all hold `i`. -/
def newcomers (i : Fin n) (c : Config n) (σ : Samples n q) : ℕ :=
  (Finset.univ.filter fun v => c v ≠ i ∧ ∀ a, c (σ v a) = i).card

omit [NeZero n] in
/-- Ignoring losses: after a round, group `i` has at most `N_i + Γ` holders. -/
lemma size_update_le (i : Fin n) (c : Config n) (σ : Samples n q) :
    size n i (update n q c σ) ≤ size n i c + newcomers n q i c σ := by
  unfold size TwoChoices.size newcomers
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro v hv
  have hv' : update n q c σ v = i := (Finset.mem_filter.1 hv).2
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  unfold update at hv'
  by_cases h : ∀ a, c (σ v a) = c (σ v 0)
  · simp only [h, implies_true, ite_true] at hv'
    by_cases hc : c v = i
    · exact Or.inl ⟨Finset.mem_univ _, hc⟩
    · exact Or.inr ⟨Finset.mem_univ _, hc, fun a => (h a).trans hv'⟩
  · simp only [h, ite_false] at hv'
    exact Or.inl ⟨Finset.mem_univ _, hv'⟩

omit [NeZero n] in
/-- If nobody holds `i`, nobody can join `i`. -/
lemma newcomers_of_size_zero (i : Fin n) (c : Config n) (σ : Samples n q) (h : size n i c = 0) :
    newcomers n q i c σ = 0 := by
  unfold size TwoChoices.size at h
  unfold newcomers
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h ⊢
  intro v _ hv
  exact h (Finset.mem_univ _) (hv.2 0)

omit [NeZero q] in
/-- The chance that all `q` samples of one agent hold `i` is `(j/n)^q`. -/
lemma integral_tuple (i : Fin n) (c : Config n) (x y : ℝ) :
    ∫ f, (if ∀ a, c (f a) = i then x else y) ∂(tupleLaw n q)
      = ((size n i c : ℝ) / n) ^ q * x + (1 - ((size n i c : ℝ) / n) ^ q) * y := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hsing : ∀ f : Fin q → Fin n, (tupleLaw n q).real {f} = 1 / (n : ℝ) ^ q := by
    intro f
    rw [measureReal_def, tupleLaw, uniformOn_univ, Measure.count_singleton]
    simp [ENNReal.toReal_inv]
  rw [integral_fintype (hf := Integrable.of_finite)]
  simp only [hsing, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun f : Fin q → Fin n => ∀ a, c (f a) = i).card
      = size n i c ^ q := by
    rw [show (Finset.univ.filter fun f : Fin q → Fin n => ∀ a, c (f a) = i)
        = Fintype.piFinset (fun _ : Fin q => Finset.univ.filter fun v => c v = i) by
      ext f; simp, Fintype.card_piFinset]
    simp [size, TwoChoices.size]
  have hcard' : (Finset.univ.filter fun f : Fin q → Fin n => ¬ ∀ a, c (f a) = i).card
      = n ^ q - size n i c ^ q := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hcard]
    simp
  have hle : size n i c ^ q ≤ n ^ q := Nat.pow_le_pow_left (TwoChoices.size_le n i c) q
  rw [hcard, hcard', Nat.cast_sub hle]
  push_cast
  rw [div_pow]
  field_simp

/-- **One round of the proof of Proposition `prop:qlower`.** For every configuration `c`, opinion `i`,
`k` and `s ≥ 0`, `𝔼[φ(N_i(update c σ))] ≤ φ(N_i(c))·e^{s/n^{q-1}}` over the uniform samples `σ`. -/
theorem step_phiq_le (i : Fin n) (c : Config n) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ σ, phiq q k s (size n i (update n q c σ)) ∂(sampleLaw n q)
      ≤ phiq q k s (size n i c) * exp (s / (n : ℝ) ^ (q - 1)) := by
  set j := size n i c with hj
  set a : ℝ := s / (j : ℝ) ^ q with ha
  have ha0 : 0 ≤ a := by positivity
  have hpt : ∀ σ, phiq q k s (size n i (update n q c σ))
      ≤ phiq q k s j * (1 + a) ^ newcomers n q i c σ := by
    intro σ
    have h1 := phiq_mono q k hs (size_update_le n q i c σ)
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · have hΓ := newcomers_of_size_zero n q i c σ hj0
      rw [hΓ] at h1 ⊢
      simpa using h1
    · exact h1.trans (phiq_add_le q k hs hjpos _)
  set g : Fin n → (Fin q → Fin n) → ℝ :=
    fun v f => if c v ≠ i ∧ ∀ a, c (f a) = i then 1 + a else 1 with hg
  have hprod : ∀ σ, (1 + a) ^ newcomers n q i c σ = ∏ v, g v (σ v) := by
    intro σ
    rw [hg, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  have hint : ∫ σ, ∏ v, g v (σ v) ∂(sampleLaw n q) = (1 + ((j : ℝ) / n) ^ q * a) ^ (n - j) := by
    rw [sampleLaw, integral_fintype_prod_eq_prod]
    have hfac : ∀ v, ∫ f, g v f ∂(tupleLaw n q)
        = if c v ≠ i then 1 + ((j : ℝ) / n) ^ q * a else 1 := by
      intro v
      by_cases hv : c v = i
      · simp [hg, hv]
      · have : (fun f : Fin q → Fin n => g v f) =
            fun f => if ∀ a, c (f a) = i then 1 + a else 1 := by
          funext f; simp [hg, hv]
        rw [this, integral_tuple]
        simp only [ne_eq, hv, not_false_eq_true, ite_true]
        ring
    simp_rw [hfac]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun v : Fin n => c v = i)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    simp only [ne_eq]
    rw [hj, size, TwoChoices.size]
    omega
  have hintegrable : ∀ f : Samples n q → ℝ, Integrable f (sampleLaw n q) := fun f => Integrable.of_finite
  calc ∫ σ, phiq q k s (size n i (update n q c σ)) ∂(sampleLaw n q)
      ≤ ∫ σ, phiq q k s j * ∏ v, g v (σ v) ∂(sampleLaw n q) :=
        integral_mono (hintegrable _) (hintegrable _) fun σ => by rw [← hprod]; exact hpt σ
    _ = phiq q k s j * (1 + ((j : ℝ) / n) ^ q * a) ^ (n - j) := by rw [integral_const_mul, hint]
    _ ≤ phiq q k s j * exp (s / (n : ℝ) ^ (q - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (phiq_pos q k hs j).le
        rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · rw [hj0]
          have : ((0 : ℕ) : ℝ) / n = 0 := by simp
          rw [this, zero_pow (NeZero.ne q), zero_mul, add_zero, one_pow]
          exact one_le_exp (by positivity)
        · exact comparison_step_q (Nat.pos_of_neZero q) hjpos (TwoChoices.size_le n i c) hs

/-! ### The chain -/

/-- One round as a Markov kernel on configurations. -/
noncomputable def stepKernel : Kernel (Config n) (Config n) where
  toFun c := (sampleLaw n q).map (update n q c)
  measurable' := Measurable.of_discrete

instance : IsMarkovKernel (stepKernel n q) :=
  ⟨fun c => (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete (f := update n q c)).aemeasurable).2 inferInstance⟩

/-- Round `t + 1` given the history up to time `t`: it depends only on the configuration at time `t`. -/
noncomputable def roundKernel (t : ℕ) : Kernel (Π _ : Finset.Iic t, Config n) (Config n) :=
  (stepKernel n q).comap (fun x => x ⟨t, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

instance (t : ℕ) : IsMarkovKernel (roundKernel n q t) := by unfold roundKernel; infer_instance

/-- The law of the `q`-sample trajectory `(C_t)_{t ≥ 0}` started from `c₀` (Ionescu-Tulcea). -/
noncomputable def chain (c₀ : Config n) : Measure (ℕ → Config n) :=
  Kernel.traj (X := fun _ => Config n) (roundKernel n q) 0 (fun _ => c₀)

instance (c₀ : Config n) : IsProbabilityMeasure (chain n q c₀) := by unfold chain; infer_instance

/-- The chain starts at `c₀`. -/
lemma chain_start (c₀ : Config n) : ∀ᵐ ω ∂(chain n q c₀), ω 0 = c₀ := by
  have hmap : (chain n q c₀).map (Preorder.frestrictLe 0) = Measure.dirac (fun _ => c₀) := by
    rw [chain, ← Kernel.map_apply _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe_of_le le_rfl, Kernel.deterministic_apply]
    rfl
  have h : ∀ᵐ x ∂(chain n q c₀).map (Preorder.frestrictLe 0),
      x ⟨0, Finset.mem_Iic.2 le_rfl⟩ = c₀ := by
    rw [hmap, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  exact ae_of_ae_map (Preorder.measurable_frestrictLe 0).aemeasurable h

/-- **The one-step `φ`-growth property of the `q`-sample chain.** Given the history up to time `t`, the
expected `φ(N_i(t+1))` is at most `φ(N_i(t))·e^{s/n^{q-1}}`. -/
theorem chain_phiq_step (c₀ : Config n) (i : Fin n) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (t : ℕ) :
    (chain n q c₀)[fun ω => phiq q k s (size n i (ω (t + 1))) | TwoChoices.hist n t]
      ≤ᵐ[chain n q c₀] fun ω => phiq q k s (size n i (ω t)) * exp (s / (n : ℝ) ^ (q - 1)) := by
  set F : Config n → ℝ := fun z => phiq q k s (size n i z) with hF
  have hint : Integrable (fun ω : ℕ → Config n => F (ω (t + 1))) (chain n q c₀) := by
    refine Integrable.of_bound (C := phiq q k s n) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((Measurable.of_discrete (f := F)).comp
        (measurable_pi_apply (X := fun _ : ℕ => Config n) (t + 1))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (phiq_pos q k hs _).le]
      exact phiq_mono q k hs (TwoChoices.size_le n i _)
  have h := Kernel.condExp_traj (X := fun _ => Config n) (κ := roundKernel n q) (x₀ := fun _ => c₀)
    (Nat.zero_le t) hint
  filter_upwards [h] with ω hω
  refine (Eq.le hω).trans ?_
  have hmeas : Measurable fun y : ℕ → Config n => y (t + 1) := measurable_pi_apply _
  have h1 : ∫ y, F (y (t + 1)) ∂(Kernel.traj (roundKernel n q) t (Preorder.frestrictLe t ω))
      = ∫ z, F z ∂(roundKernel n q t (Preorder.frestrictLe t ω)) := by
    rw [← integral_map hmeas.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      ← Kernel.map_apply _ hmeas, Kernel.map_traj_succ_self]
  have h2 : ∫ z, F z ∂(roundKernel n q t (Preorder.frestrictLe t ω))
      = ∫ σ, F (update n q (ω t) σ) ∂(sampleLaw n q) := by
    show ∫ z, F z ∂((sampleLaw n q).map (update n q (ω t))) = _
    rw [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [h1, h2]
  exact step_phiq_le n q i (ω t) k hs

end QSample

end ReportFacts

/-! ### Proposition `prop:qlower` for the `q`-sample chain -/

namespace ReportFacts

open QSample Filter Topology

lemma rpow_sub_one_natCast (x : ℝ) {q : ℕ} (hq : 1 ≤ q) : x ^ ((q : ℝ) - 1) = x ^ (q - 1) := by
  rw [show (q : ℝ) - 1 = ((q - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hq]; simp, rpow_natCast]

/-- The small-group term of the proof of Proposition `prop:qlower`: for `A ≥ 0` and `δ > 0` there are
`η ∈ (0, 1/2]` and `ℓ₀` such that for `ℓ ≥ ℓ₀` and every integer `k` with `η ℓ ≤ k ≤ η ℓ + 1`, with
`s = (Aℓ)^q`: `k·log(1 + s/k^q) + q·k ≤ δ ℓ`. -/
lemma small_group_term_q {q : ℕ} (hq : 1 ≤ q) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∃ ℓ₀ : ℝ, ∀ ℓ ≥ ℓ₀, ∀ k : ℕ, η * ℓ ≤ k → (k : ℝ) ≤ η * ℓ + 1 →
      k * log (1 + (A * ℓ) ^ q / (k : ℝ) ^ q) + q * k ≤ δ * ℓ := by
  set B := A ^ q with hB
  have hB0 : 0 ≤ B := by positivity
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set f : ℝ → ℝ := fun η => η * (log (1 + B) + q) - q * (η * log η) with hf
  have hfc : Continuous f := (continuous_id.mul continuous_const).sub
    (continuous_const.mul continuous_mul_log)
  have hf0 : f 0 = 0 := by simp [hf]
  obtain ⟨ε, hε, hball⟩ := Metric.continuous_iff.mp hfc 0 (δ / 2) (by positivity)
  set η := min (ε / 2) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hfη : f η < δ / 2 := by
    have := hball η (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη0]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    rw [hf0, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hηq : 0 < η ^ q := by positivity
  set M := log (1 + B / η ^ q) + q with hM
  have hlog0 : 0 ≤ log (1 + B / η ^ q) := log_nonneg (by
    have : 0 ≤ B / η ^ q := by positivity
    linarith)
  have hMpos : 0 < M := by rw [hM]; linarith
  have hηM : η * M < δ / 2 := by
    have hlog : log (1 + B / η ^ q) ≤ log (1 + B) - q * log η := by
      have hηq1 : η ^ q ≤ 1 := pow_le_one₀ hη0.le (by linarith)
      have h1 : 1 + B / η ^ q ≤ (1 + B) / η ^ q := by
        rw [le_div_iff₀ hηq, add_mul, div_mul_cancel₀ _ hηq.ne']
        linarith
      calc log (1 + B / η ^ q) ≤ log ((1 + B) / η ^ q) := log_le_log (by positivity) h1
        _ = log (1 + B) - q * log η := by
            rw [log_div (by positivity) hηq.ne', log_pow]
    have : η * M ≤ f η := by
      simp only [hM, hf]
      have := mul_le_mul_of_nonneg_left hlog hη0.le
      linarith
    linarith
  refine ⟨η, hη0, hη1, 2 * M / δ, fun ℓ hℓ k hk1 hk2 => ?_⟩
  have hℓpos : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk1
  have hratio : (A * ℓ) ^ q / (k : ℝ) ^ q ≤ B / η ^ q := by
    rw [← div_pow, hB, ← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ hk0 hη0]
    have := mul_le_mul_of_nonneg_left hk1 hA
    linarith
  have hlogk : log (1 + (A * ℓ) ^ q / (k : ℝ) ^ q) ≤ log (1 + B / η ^ q) :=
    log_le_log (by positivity) (by linarith)
  have h2 : M ≤ δ / 2 * ℓ := by
    have := hℓ
    rw [ge_iff_le, div_le_iff₀ hδ] at this
    linarith
  calc k * log (1 + (A * ℓ) ^ q / (k : ℝ) ^ q) + q * k
      ≤ k * M := by rw [hM, mul_add]; nlinarith
    _ ≤ (η * ℓ + 1) * M := mul_le_mul_of_nonneg_right hk2 hMpos.le
    _ = η * M * ℓ + M := by ring
    _ ≤ δ / 2 * ℓ + δ / 2 * ℓ := by nlinarith
    _ = δ * ℓ := by ring

lemma tail_aux {B δ n ℓ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hn : 0 < n) (hl : ℓ ≤ 2 * √n)
    (hs : 4 * B / δ ≤ √n) : B * (ℓ / n) ≤ δ / 2 := by
  have hsq : √n * √n = n := mul_self_sqrt hn.le
  have hsqpos : 0 < √n := sqrt_pos.mpr hn
  have h1 : B * (ℓ / n) ≤ B * (2 * √n / n) := by gcongr
  have h2 : 2 * √n / n = 2 / √n := by
    rw [div_eq_div_iff hn.ne' hsqpos.ne', mul_assoc, hsq]
  have h3 : 4 * B ≤ δ * √n := by have := (div_le_iff₀ hδ).mp hs; linarith
  have h4 : B * (2 / √n) ≤ δ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hsqpos two_pos]; linarith
  rw [h2] at h1
  linarith

/-- **Proposition `prop:qlower` (Lower bound for `q` samples), explicit form, for the `q`-sample chain.**
Fix an integer `q ≥ 2`. For `c, δ > 0` there are `η > 0` and `n₀` such that for `n ≥ n₀`, every horizon
`H ≤ c·(n/log n)^{q-1}` and every start in which each opinion has at most `η·log n` holders, the probability
that the `q`-sample chain reaches consensus within `H` rounds is at most `n^{1 - (𝒞_q/c)^{1/(q-1)} + δ}`,
with `𝒞_q = (q-1)^{q-1}·(π/(q·sin(π/q)))^q`. For `c < 𝒞_q` and small `δ` this tends to `0`. -/
theorem qlower_explicit {q : ℕ} [NeZero q] (hq : 2 ≤ q) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ H : ℕ,
      (H : ℝ) ≤ c * ((n : ℝ) / log n) ^ (q - 1) →
      ∀ c₀ : QSample.Config n, (∀ i, (QSample.size n i c₀ : ℝ) ≤ η * log n) →
        (QSample.chain n q c₀).real {ω | ∃ t ≤ H, ∃ i, QSample.size n i (ω t) = n}
          ≤ (n : ℝ) ^ (1 - (C q / c) ^ (1 / ((q : ℝ) - 1)) + δ) := by
  have hq1 : 1 ≤ q := by omega
  set Q : ℝ := (q : ℝ) with hQ
  have hQ2 : (2 : ℝ) ≤ Q := by rw [hQ]; exact_mod_cast hq
  have hQ1 : (1 : ℝ) < Q := by linarith
  set I := π / (Q * sin (π / Q)) with hI
  have hsin : 0 < sin (π / Q) := sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hQ1)
  have hI0 : 0 < I := by positivity
  set A := (I / c) ^ (Q - 1)⁻¹ with hA
  have hA0 : 0 < A := rpow_pos_of_pos (by positivity) _
  obtain ⟨η, hη0, hη1, ℓ₀, hsmall⟩ := small_group_term_q hq1 hA0.le (half_pos hδ)
  set B := A ^ q with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, max ℓ₀ 4 ≤ log m := by
    obtain ⟨m, hm⟩ := exists_nat_gt (exp (max ℓ₀ 4))
    exact ⟨m, by rw [← log_exp (max ℓ₀ 4)]; exact log_le_log (exp_pos _) hm.le⟩
  refine ⟨η, hη0, max m (⌈(4 * B / δ) ^ 2⌉₊ + 2), fun n hn _ H hH c₀ hc₀ => ?_⟩
  have hnm : m ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : ⌈(4 * B / δ) ^ 2⌉₊ + 2 ≤ n := le_trans (le_max_right _ _) hn
  set ℓ := log n with hℓdef
  have hm0 : (0 : ℝ) < m := by
    by_contra h
    have : (m : ℝ) = 0 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
    rw [this, log_zero] at hm
    linarith [le_max_right ℓ₀ 4]
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le hm0 (by exact_mod_cast hnm)
  have hℓ : max ℓ₀ 4 ≤ ℓ := le_trans hm (log_le_log hm0 (by exact_mod_cast hnm))
  have hℓ4 : 4 ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hℓ0 : ℓ₀ ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓpos : 0 < ℓ := by linarith
  have hℓn : ℓ ≤ n - 1 := log_le_sub_one_of_pos hnpos
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast (le_trans (by omega) hn2 : 2 ≤ n)
  -- The common lower index `K = ⌈η ℓ⌉`.
  set K := ⌈η * ℓ⌉₊ with hK
  have hK1 : η * ℓ ≤ K := Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ η * ℓ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hKpos : 1 ≤ K := by
    have : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK1
    exact_mod_cast this
  have hKn : K < n := by
    have : (K : ℝ) < n := by nlinarith
    exact_mod_cast this
  -- The tilt `s^{1/q} = (I/c)^{1/(q-1)}·log n`.
  set σ := A * ℓ with hσ
  have hσ0 : 0 < σ := by positivity
  set s := σ ^ q with hs
  have hs0 : 0 < s := by positivity
  have hsroot : s ^ (1 / Q) = σ := by
    rw [hs, ← rpow_natCast, one_div, ← hQ, rpow_rpow_inv hσ0.le (by linarith)]
  set ρ := s / (n : ℝ) ^ (q - 1) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  -- Lemma `lem:comparison` for the `q`-sample chain, for every opinion.
  have hcomp := growthq_bound_union (μ := QSample.chain n q c₀) (𝒢 := TwoChoices.hist n)
    (Finset.univ : Finset (Fin n)) (q := q) (n := n) (L := n) (H := H) hs0.le hρ0
    (fun i => QSample.size n i c₀) (fun i t ω => QSample.size n i (ω t))
    (fun i t => TwoChoices.size_adapted n i t) (fun i t ω => TwoChoices.size_le n i (ω t))
    (fun i => by
      filter_upwards [QSample.chain_start n q c₀] with ω hω
      rw [hω])
    (fun i t => QSample.chain_phiq_step n q c₀ i _ hs0.le t)
  -- Each product is at most the product from `K`, bounded by `qlaplace_prod`.
  set E := -(Q * I * σ) + K * log (1 + s / (K : ℝ) ^ q) + Q * K + ρ with hE
  have hlap : ∏ r ∈ Finset.Ico K n, (1 + s / (r : ℝ) ^ q)⁻¹ ≤ exp E := by
    have h := qlaplace_prod (q := Q) hQ2 hs0 hKpos hKn
    simp only [hQ, rpow_natCast] at h
    rw [rpow_sub_one_natCast _ hq1, ← hQ, hsroot] at h
    exact h
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∏ r ∈ Finset.Ico (QSample.size n i c₀) n, (1 + s / (r : ℝ) ^ q)⁻¹ ≤ exp E := by
    intro i _
    have hki : QSample.size n i c₀ ≤ K := by
      have := hc₀ i
      exact_mod_cast (le_trans this hK1 : (QSample.size n i c₀ : ℝ) ≤ K)
    rw [← Finset.prod_Ico_consecutive (fun r : ℕ => (1 + s / (r : ℝ) ^ q)⁻¹) hki hKn.le]
    have hle1 : ∏ r ∈ Finset.Ico (QSample.size n i c₀) K, (1 + s / (r : ℝ) ^ q)⁻¹ ≤ 1 :=
      Finset.prod_le_one₀ (fun r _ => by positivity) fun r _ =>
        inv_le_one_of_one_le₀ (by have : 0 ≤ s / (r : ℝ) ^ q := by positivity
                                  linarith)
    have hnn : 0 ≤ ∏ r ∈ Finset.Ico K n, (1 + s / (r : ℝ) ^ q)⁻¹ :=
      Finset.prod_nonneg fun r _ => by positivity
    calc _ ≤ 1 * ∏ r ∈ Finset.Ico K n, (1 + s / (r : ℝ) ^ q)⁻¹ := mul_le_mul_of_nonneg_right hle1 hnn
      _ ≤ exp E := by rw [one_mul]; exact hlap
  have hsum : ∑ i : Fin n, ∏ r ∈ Finset.Ico (QSample.size n i c₀) n, (1 + s / (r : ℝ) ^ q)⁻¹
      ≤ n * exp E := by
    calc _ ≤ ∑ _i : Fin n, exp E := Finset.sum_le_sum hterm
      _ = n * exp E := by simp
  -- The rent: `ρH ≤ s·c/ℓ^{q-1}`.
  have hℓq : 0 < ℓ ^ (q - 1) := by positivity
  have hnq : 0 < (n : ℝ) ^ (q - 1) := by positivity
  have hrent : ρ * H ≤ s * c / ℓ ^ (q - 1) := by
    rw [div_pow] at hH
    calc ρ * H ≤ ρ * (c * ((n : ℝ) ^ (q - 1) / ℓ ^ (q - 1))) := mul_le_mul_of_nonneg_left hH hρ0
      _ = s * c / ℓ ^ (q - 1) := by rw [hρ]; field_simp
  -- The optimum: `s·c/ℓ^{q-1} - q·I·s^{1/q} = -(𝒞_q/c)^{1/(q-1)}·ℓ`.
  have hopt : s * c / ℓ ^ (q - 1) - Q * I * σ = -((C q / c) ^ (1 / (Q - 1)) * ℓ) := by
    have h := qlower_exponent (q := Q) (I := I) (c := c) (ℓ := ℓ) hQ1 hI0 hc hℓpos
    rw [← hA, ← hσ] at h
    simp only [hQ, rpow_natCast] at h
    rw [rpow_sub_one_natCast _ hq1, rpow_sub_one_natCast _ hq1, ← hQ] at h
    rw [hs, one_div, C, ← hQ, ← hI]
    exact h
  -- The small-group term and the tail term.
  have hsmallK : K * log (1 + s / (K : ℝ) ^ q) + Q * K ≤ δ / 2 * ℓ := hsmall ℓ hℓ0 K hK1 hK2
  have htail : ρ ≤ δ / 2 * ℓ := by
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hρ ⊢
    have hρeq : ρ = B * ℓ * (ℓ / n) ^ p := by
      rw [hρ, hs, hσ, hB, mul_pow, div_pow, pow_succ]
      field_simp
      ring
    have hln : ℓ / n ≤ 1 := by rw [div_le_one hnpos]; linarith
    have hp : p ≠ 0 := by omega
    have hpow : (ℓ / n) ^ p ≤ ℓ / n := pow_le_of_le_one (by positivity) hln hp
    have hsqpos : 0 < √(n : ℝ) := sqrt_pos.mpr hnpos
    have hl2 : ℓ ≤ 2 * √(n : ℝ) := by
      have h1 : log √(n : ℝ) ≤ √(n : ℝ) - 1 := log_le_sub_one_of_pos hsqpos
      rw [log_sqrt hnpos.le] at h1
      rw [hℓdef]; linarith
    have hsqbig : 4 * B / δ ≤ √(n : ℝ) := by
      have h1 : (4 * B / δ) ^ 2 ≤ (n : ℝ) := by
        have := Nat.le_ceil ((4 * B / δ) ^ 2)
        have h2 : ((⌈(4 * B / δ) ^ 2⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn2
        push_cast at h2
        linarith
      calc 4 * B / δ = √((4 * B / δ) ^ 2) := (sqrt_sq (by positivity)).symm
        _ ≤ √(n : ℝ) := sqrt_le_sqrt h1
    have hln2 : B * (ℓ / n) ≤ δ / 2 := tail_aux hB0 hδ hnpos hl2 hsqbig
    calc ρ = B * ℓ * (ℓ / n) ^ p := hρeq
      _ ≤ B * ℓ * (ℓ / n) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ℓ * (B * (ℓ / n)) := by ring
      _ ≤ ℓ * (δ / 2) := mul_le_mul_of_nonneg_left hln2 hℓpos.le
      _ = δ / 2 * ℓ := by ring
  -- Consensus needs some opinion to reach `n` holders.
  have hsub : {ω : ℕ → QSample.Config n | ∃ t ≤ H, ∃ i, QSample.size n i (ω t) = n}
      ⊆ {ω | ∃ i ∈ (Finset.univ : Finset (Fin n)), ∃ t ≤ H, n ≤ QSample.size n i (ω t)} := by
    rintro ω ⟨t, ht, i, hi⟩
    exact ⟨i, Finset.mem_univ _, t, ht, hi.ge⟩
  calc (QSample.chain n q c₀).real {ω | ∃ t ≤ H, ∃ i, QSample.size n i (ω t) = n}
      ≤ exp (ρ * H) * ∑ i : Fin n, ∏ r ∈ Finset.Ico (QSample.size n i c₀) n, (1 + s / (r : ℝ) ^ q)⁻¹ :=
        (measureReal_mono hsub).trans hcomp
    _ ≤ exp (s * c / ℓ ^ (q - 1)) * (n * exp E) :=
        mul_le_mul (exp_le_exp.mpr hrent) hsum
          (Finset.sum_nonneg fun i _ => Finset.prod_nonneg fun r _ => by positivity) (exp_pos _).le
    _ = exp (ℓ + (s * c / ℓ ^ (q - 1) - Q * I * σ) + (K * log (1 + s / (K : ℝ) ^ q) + Q * K) + ρ) := by
        rw [hℓdef, ← exp_log hnpos, ← exp_add, ← exp_add, log_exp, hE]
        congr 1; ring
    _ ≤ exp (ℓ + -((C q / c) ^ (1 / (Q - 1)) * ℓ) + δ / 2 * ℓ + δ / 2 * ℓ) := by
        apply exp_le_exp.mpr
        rw [hopt]
        linarith
    _ = (n : ℝ) ^ (1 - (C q / c) ^ (1 / ((q : ℝ) - 1)) + δ) := by
        rw [rpow_def_of_pos hnpos, ← hℓdef, ← hQ]
        congr 1; ring

/-- `𝒞_q > 0` for `q ≥ 2`. -/
lemma C_pos {q : ℕ} (hq : 2 ≤ q) : 0 < C q := by
  have hQ1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hsin : 0 < sin (π / q) := sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hQ1)
  have h1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  unfold C
  positivity

/-- **Proposition `prop:qlower` (Lower bound for `q` samples), for the `q`-sample chain.** Fix an integer
`q ≥ 2` and `c < 𝒞_q`. For every `n ≥ 1` take a start `c₀ n` of `n` agents in which the largest group has
`o(log n)` holders. Then the probability that the `q`-sample chain reaches consensus within
`c·(n/log n)^{q-1}` rounds tends to `0`. (Agents are indexed by `n + 1` so that `n + 1 ≥ 1`; rounds are
integers, so `T ≤ c·(n/log n)^{q-1}` means `T ≤ ⌊c·(n/log n)^{q-1}⌋`.) -/
theorem qlower {q : ℕ} [NeZero q] (hq : 2 ≤ q) {c : ℝ} (hc : c < C q)
    (c₀ : ∀ n : ℕ, QSample.Config (n + 1))
    (hsmall : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, (QSample.size (n + 1) i (c₀ n) : ℝ) ≤ ε * log (n + 1 : ℕ)) :
    Tendsto (fun n : ℕ => (QSample.chain (n + 1) q (c₀ n)).real
        {ω | ∃ t ≤ ⌊c * (((n + 1 : ℕ) : ℝ) / log (n + 1 : ℕ)) ^ (q - 1)⌋₊,
          ∃ i, QSample.size (n + 1) i (ω t) = n + 1})
      atTop (𝓝 0) := by
  have hC := C_pos hq
  set c' := max c (C q / 2) with hc'
  have hc'0 : 0 < c' := lt_of_lt_of_le (half_pos hC) (le_max_right _ _)
  have hc'C : c' < C q := max_lt hc (half_lt_self hC)
  have hQ1 : (0 : ℝ) < 1 / ((q : ℝ) - 1) := by
    have : (1 : ℝ) < q := by exact_mod_cast hq
    have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    positivity
  set g := (C q / c') ^ (1 / ((q : ℝ) - 1)) - 1 with hg
  have hg0 : 0 < g := by
    have : 1 < (C q / c') ^ (1 / ((q : ℝ) - 1)) :=
      one_lt_rpow ((one_lt_div hc'0).mpr hc'C) hQ1
    linarith
  obtain ⟨η, hη, n₀, h⟩ := qlower_explicit hq hc'0 (half_pos hg0)
  have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(g / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (half_pos hg0)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [hsmall η hη, eventually_ge_atTop n₀] with n hn hn₀
  set m := n + 1 with hm
  set x := ((m : ℝ) / log m) ^ (q - 1) with hx
  have hx0 : 0 ≤ x := by
    have : 0 ≤ log (m : ℝ) := log_natCast_nonneg m
    positivity
  have hH : ((⌊c * x⌋₊ : ℕ) : ℝ) ≤ c' * x := by
    rcases le_or_gt 0 (c * x) with h0 | h0
    · exact (Nat.floor_le h0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0)
    · rw [Nat.floor_eq_zero.mpr (by linarith)]
      push_cast
      positivity
  have := h m (by omega) ⌊c * x⌋₊ hH (c₀ n) hn
  refine this.trans (le_of_eq ?_)
  congr 1
  rw [hg]; ring

end ReportFacts

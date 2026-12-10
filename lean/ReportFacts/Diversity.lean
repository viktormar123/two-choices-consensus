import ReportFacts.Collision
import ReportFacts.GroupNoise
import ReportFacts.Energy

/-!
# Diversity survives (Corollary `cor:diversity`)

Let `𝒩_t := #{i : N_i(t) > 0}` be the number of opinions present after `t` rounds.

* `numOpinions_update_le`: an opinion that disappears never returns, so `𝒩` is nonincreasing along every round.
* `switch_le`: one agent changes its opinion in a round with probability at most `D_t/n`.
* `switch_mean`: on the chain, `𝔼[𝟙{t < T_J}·𝟙{the agent switches in round t+1}] ≤ e^{3Jt/n}·D_0/n`, by
  `eq:collision-mean` (`collision_mean`).
* `diversity_core`: the report's proof of Corollary `cor:diversity` (Appendix `app:proofs`) for fixed `n`, with the
  three error terms explicit.
* `diversity`: Corollary `cor:diversity` in explicit form. Theorem `thm:lower` is discharged with
  `lower_bound_twoChoices`. The uniform upper bound of Theorem `thm:main` is the hypothesis `hmain`, stated exactly
  as the first display of Theorem `thm:main`.
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts.TwoChoices

variable (n : ℕ) [NeZero n]

/-- `𝒩 = #{i : N_i > 0}`, the number of opinions present in a configuration. -/
def numOpinions (c : Config n) : ℕ := (Finset.univ.filter fun i => 0 < size n i c).card

omit [NeZero n] in
/-- An opinion that disappears never returns: `𝒩` does not increase in a round. -/
lemma numOpinions_update_le (c : Config n) (σ : Samples n) :
    numOpinions n (update n c σ) ≤ numOpinions n c := by
  unfold numOpinions
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_contra h
  have h0 : size n i c = 0 := by omega
  have := size_update_le n i c σ
  rw [h0, newcomers_of_size_zero n i c σ h0] at this
  omega

/-- One agent switches in a round with probability at most `D/n`. -/
lemma switch_le (c : Config n) (v : Fin n) :
    ∫ σ, (if update n c σ v = c v then (0 : ℝ) else 1) ∂(sampleLaw n) ≤ collision n c / n := by
  have h1 : ∫ σ, (if update n c σ v = c v then (0 : ℝ) else 1) ∂(sampleLaw n)
      = ∫ p, (if lab n c v p = c v then (0 : ℝ) else 1) ∂(pairLaw n) :=
    integral_one_agent n v (fun p => if lab n c v p = c v then (0 : ℝ) else 1)
  have h2 : ∫ p, (if lab n c v p = c v then (0 : ℝ) else 1) ∂(pairLaw n) = 1 - lp n c v (c v) := by
    rw [← integral_indicator_lab]
    have : ∀ p, (if lab n c v p = c v then (0 : ℝ) else 1) = 1 - (if lab n c v p = c v then 1 else 0) :=
      fun p => by by_cases h : lab n c v p = c v <;> simp [h]
    simp_rw [this]
    rw [integral_sub (integrable_const _) Integrable.of_finite]
    simp
  have h3 := lab_prob_in n c v (c v) rfl
  rw [h1, h2, lp, h3]
  have : 0 ≤ ((size n (c v) c : ℝ) / n) ^ 2 := sq_nonneg _
  linarith

omit [NeZero n] in
lemma measurable_consecutive (F : Config n → Config n → ℝ) (t : ℕ) :
    Measurable fun ω : ℕ → Config n => F (ω t) (ω (t + 1)) := by
  have hm : Measurable (Function.uncurry F ∘ fun ω : ℕ → Config n => (ω t, ω (t + 1))) :=
    (Measurable.of_discrete (f := Function.uncurry F)).comp
      ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
  exact hm

omit [NeZero n] in
/-- A bounded factor times a function of two consecutive configurations is integrable. -/
lemma integrable_mul_consecutive (μ : Measure (ℕ → Config n)) [IsProbabilityMeasure μ]
    {A : (ℕ → Config n) → ℝ} (hA : StronglyMeasurable A) (hA1 : ∀ ω, |A ω| ≤ 1)
    (F : Config n → Config n → ℝ) (t : ℕ) :
    Integrable (fun ω : ℕ → Config n => A ω * F (ω t) (ω (t + 1))) μ := by
  refine Integrable.of_bound (C := ∑ p : Config n × Config n, |Function.uncurry F p|)
    (hA.mul (measurable_consecutive n F t).stronglyMeasurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hF : |F (ω t) (ω (t + 1))| ≤ ∑ p : Config n × Config n, |Function.uncurry F p| :=
    Finset.single_le_sum (f := fun p : Config n × Config n => |Function.uncurry F p|)
      (fun p _ => abs_nonneg _) (Finset.mem_univ (ω t, ω (t + 1)))
  nlinarith [abs_nonneg (A ω), abs_nonneg (F (ω t) (ω (t + 1))), hA1 ω]

/-- The tower step for a factor known at time `t` and a function of `(C_t, C_{t+1})`. -/
lemma integral_mul_consecutive (c₀ : Config n) {t : ℕ} {A : (ℕ → Config n) → ℝ}
    (hAm : StronglyMeasurable[hist n t] A) (hA1 : ∀ ω, |A ω| ≤ 1) (F : Config n → Config n → ℝ) :
    ∫ ω, A ω * F (ω t) (ω (t + 1)) ∂(chain n c₀)
      = ∫ ω, A ω * ∫ σ, F (ω t) (update n (ω t) σ) ∂(sampleLaw n) ∂(chain n c₀) := by
  set μ := chain n c₀
  set Y : (ℕ → Config n) → ℝ := fun ω => F (ω t) (ω (t + 1))
  have hYint : Integrable Y μ := by
    simpa using integrable_mul_consecutive n μ (A := fun _ => 1) stronglyMeasurable_const (by simp) F t
  have hAYint : Integrable (A * Y) μ := integrable_mul_consecutive n μ (hAm.mono ((hist n).le t)) hA1 F t
  change ∫ ω, (A * Y) ω ∂μ = _
  rw [← integral_condExp ((hist n).le t)]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hAm hAYint hYint,
    chain_condExp_pair n c₀ F t] with ω h1 h2
  rw [h1, Pi.mul_apply, h2]

/-- **A chosen holder rarely switches.** Before `T_J`, agent `v` switches in round `t+1` with probability
at most `𝔼[D_t·𝟙{t < T_J}]/n ≤ e^{3Jt/n}·D_0/n`, by `eq:collision-mean`. -/
lemma switch_mean (c₀ : Config n) (J t : ℕ) (v : Fin n) :
    ∫ ω, below J t ω * (if ω (t + 1) v = ω t v then (0 : ℝ) else 1) ∂(chain n c₀)
      ≤ exp (3 * J * t / n) * collision n c₀ / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hAm : StronglyMeasurable[hist n t] (below (n := n) J t) := below_adapted J t
  have hA1 : ∀ ω, |below (n := n) J t ω| ≤ 1 := fun ω => by
    rw [abs_of_nonneg (below_mem J t ω).1]; exact (below_mem J t ω).2
  have hAm' : StronglyMeasurable (below (n := n) J t) := hAm.mono ((hist n).le t)
  have h1 := integral_mul_consecutive n c₀ (t := t) hAm hA1 (fun c c' => if c' v = c v then (0 : ℝ) else 1)
  rw [h1]
  have hi1 := integrable_mul_coord hAm' hA1
    (fun c => ∫ σ, (if update n c σ v = c v then (0 : ℝ) else 1) ∂(sampleLaw n)) t (chain n c₀)
  have hi2 := integrable_mul_coord hAm' hA1 (fun c => collision n c / n) t (chain n c₀)
  have hmono := integral_mono hi1 hi2 fun ω =>
    mul_le_mul_of_nonneg_left (switch_le n (ω t) v) (below_mem J t ω).1
  refine hmono.trans (le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (collision_mean c₀ J t) hn.le))
  rw [← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  ring

/-- **`𝒩_t` is nonincreasing** along almost every trajectory of the chain. -/
lemma numOpinions_antitone (c₀ : Config n) :
    ∀ᵐ ω ∂(chain n c₀), ∀ t, numOpinions n (ω (t + 1)) ≤ numOpinions n (ω t) := by
  rw [ae_all_iff]
  intro t
  have h1 := integral_mul_consecutive n c₀ (t := t) (A := fun _ => 1) stronglyMeasurable_const (by simp)
    (fun c c' => if numOpinions n c' ≤ numOpinions n c then (0 : ℝ) else 1)
  have hzero : ∀ ω : ℕ → Config n, (fun σ => (1 : ℝ) * (if numOpinions n (update n (ω t) σ)
      ≤ numOpinions n (ω t) then (0 : ℝ) else 1)) = fun _ => 0 := fun ω => by
    funext σ
    split_ifs with h
    · ring
    · exact absurd (numOpinions_update_le n (ω t) σ) h
  have hint := integrable_mul_consecutive n (chain n c₀) (A := fun _ => 1) stronglyMeasurable_const (by simp)
    (fun c c' => if numOpinions n c' ≤ numOpinions n c then (0 : ℝ) else 1) t
  have h2 : ∫ ω, (1 : ℝ) * (if numOpinions n (ω (t + 1)) ≤ numOpinions n (ω t) then (0 : ℝ) else 1)
      ∂(chain n c₀) = 0 := by
    rw [h1]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)).trans (integral_zero _ _)
    rw [← integral_const_mul, hzero ω, integral_zero]
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => by
    simp only [Pi.zero_apply]; split_ifs <;> norm_num) hint).1 h2
  filter_upwards [hae] with ω hω
  by_contra h
  simp only [Pi.zero_apply] at hω
  split_ifs at hω
  norm_num at hω

open Classical in
/-- A chosen initial holder of opinion `i` (any agent if nobody holds `i`). -/
noncomputable def chosenHolder (c₀ : Config n) (i : Fin n) : Fin n :=
  if h : ∃ v, c₀ v = i then Classical.choose h else i

omit [NeZero n] in
lemma chosenHolder_spec (c₀ : Config n) {i : Fin n} (hi : 0 < size n i c₀) : c₀ (chosenHolder n c₀ i) = i := by
  have h : ∃ v, c₀ v = i := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 hi
    exact ⟨v, (Finset.mem_filter.1 hv).2⟩
  simp only [chosenHolder, h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- **The proof of Corollary `cor:diversity` for fixed `n`** (Appendix `app:proofs`). Fix `J`, `H`, `κ > 0`
and `x` with `⌊(1-ε)·T⌋ ≤ H` whenever `T ≤ x`. Except with probability at most
`ℙ(T_J ≤ H) + H·e^{3JH/n}·D_0/(nκ) + ℙ(T > x)`, consensus happens at a first time `T`, and at time
`⌊(1-ε)·T⌋` at least a fraction `1-κ` of the initial opinions survive, `𝒩` has not increased, and every group
has fewer than `J` holders. The middle term is the union bound over rounds with `eq:collision-mean`, through
Markov's inequality. -/
theorem diversity_core (c₀ : Config n) {J H : ℕ} {κ ε x : ℝ} (hκ : 0 < κ)
    (hx : ∀ T : ℕ, (T : ℝ) ≤ x → ⌊(1 - ε) * T⌋₊ ≤ H) :
    (chain n c₀).real {ω | ¬ ∃ T : ℕ, (∃ i, size n i (ω T) = n) ∧ (∀ t < T, ¬ ∃ i, size n i (ω t) = n) ∧
        (1 - κ) * numOpinions n c₀ ≤ numOpinions n (ω ⌊(1 - ε) * T⌋₊) ∧
        numOpinions n (ω ⌊(1 - ε) * T⌋₊) ≤ numOpinions n c₀ ∧
        ∀ i, size n i (ω ⌊(1 - ε) * T⌋₊) < J}
      ≤ (chain n c₀).real {ω | ∃ i, ∃ t ≤ H, J ≤ size n i (ω t)}
        + H * exp (3 * J * H / n) * collision n c₀ / (n * κ)
        + (chain n c₀).real {ω | ∀ t : ℕ, (t : ℝ) ≤ x → ¬ ∃ i, size n i (ω t) = n} := by
  classical
  set μ := chain n c₀
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set S0 := Finset.univ.filter fun i => 0 < size n i c₀ with hS0def
  have hS0 : numOpinions n c₀ = S0.card := rfl
  set sw : Fin n → ℕ → (ℕ → Config n) → ℝ := fun i t ω =>
    below J t ω * (if ω (t + 1) (chosenHolder n c₀ i) = ω t (chosenHolder n c₀ i) then (0 : ℝ) else 1) with hsw
  set B : (ℕ → Config n) → ℝ := fun ω => ∑ i ∈ S0, ∑ t ∈ Finset.range H, sw i t ω with hBdef
  have hsw0 : ∀ i t ω, 0 ≤ sw i t ω := fun i t ω =>
    mul_nonneg (below_mem J t ω).1 (by split_ifs <;> norm_num)
  have hB0 : ∀ ω, 0 ≤ B ω := fun ω => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => hsw0 i t ω
  have hA1 : ∀ t ω, |below (n := n) J t ω| ≤ 1 := fun t ω => by
    rw [abs_of_nonneg (below_mem J t ω).1]; exact (below_mem J t ω).2
  have hswint : ∀ i t, Integrable (sw i t) μ := fun i t =>
    integrable_mul_consecutive n μ ((below_adapted J t).mono ((hist n).le t)) (hA1 t)
      (fun c c' => if c' (chosenHolder n c₀ i) = c (chosenHolder n c₀ i) then (0 : ℝ) else 1) t
  have hBint : Integrable B μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ => hswint i t
  set e := exp (3 * J * H / n) * collision n c₀ / n with he
  have hcoll : 0 ≤ collision n c₀ := collision_nonneg n c₀
  have hswmean : ∀ i, ∀ t ∈ Finset.range H, ∫ ω, sw i t ω ∂μ ≤ e := fun i t ht => by
    refine (switch_mean n c₀ J t (chosenHolder n c₀ i)).trans ?_
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hcoll) hn.le
    refine exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hn.le)
    have : (t : ℝ) ≤ H := by exact_mod_cast (Finset.mem_range.1 ht).le
    have hJ : (0 : ℝ) ≤ 3 * J := by positivity
    exact mul_le_mul_of_nonneg_left this hJ
  have hBmean : ∫ ω, B ω ∂μ ≤ S0.card * (H * e) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ => hswint i t]
    have : ∀ i ∈ S0, ∫ ω, ∑ t ∈ Finset.range H, sw i t ω ∂μ ≤ H * e := fun i _ => by
      rw [integral_finsetSum _ fun t _ => hswint i t]
      refine (Finset.sum_le_sum (hswmean i)).trans ?_
      simp
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have hcard : 1 ≤ S0.card := by
    refine Finset.card_pos.2 ⟨c₀ 0, ?_⟩
    rw [hS0def, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, size_pos n c₀ 0⟩
  have hcardR : (1 : ℝ) ≤ S0.card := by exact_mod_cast hcard
  -- Markov's inequality for the switch count.
  have hmarkov : μ.real {ω | κ * S0.card ≤ B ω} ≤ H * e / κ := by
    have h := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hB0) hBint (κ * S0.card)
    have hpos : 0 < κ * S0.card := by positivity
    rw [le_div_iff₀ hκ]
    have h2 : κ * S0.card * μ.real {ω | κ * S0.card ≤ B ω} ≤ κ * S0.card * (H * e / κ) := by
      refine h.trans (hBmean.trans (le_of_eq ?_))
      field_simp
    have := le_of_mul_le_mul_left h2 hpos
    rw [le_div_iff₀ hκ] at this
    linarith
  -- The null set.
  have hnull : μ.real {ω | ¬ (ω 0 = c₀ ∧ ∀ t, numOpinions n (ω (t + 1)) ≤ numOpinions n (ω t))} = 0 := by
    have hae : ∀ᵐ ω ∂μ, ω 0 = c₀ ∧ ∀ t, numOpinions n (ω (t + 1)) ≤ numOpinions n (ω t) := by
      filter_upwards [chain_start n c₀, numOpinions_antitone n c₀] with ω h1 h2 using ⟨h1, h2⟩
    rw [measureReal_def, ae_iff.1 hae, ENNReal.toReal_zero]
  set E1 := {ω : ℕ → Config n | ∃ i, ∃ t ≤ H, J ≤ size n i (ω t)}
  set E2 := {ω : ℕ → Config n | κ * S0.card ≤ B ω}
  set E3 := {ω : ℕ → Config n | ∀ t : ℕ, (t : ℝ) ≤ x → ¬ ∃ i, size n i (ω t) = n}
  set N := {ω : ℕ → Config n | ¬ (ω 0 = c₀ ∧ ∀ t, numOpinions n (ω (t + 1)) ≤ numOpinions n (ω t))}
  have hsub : {ω | ¬ ∃ T : ℕ, (∃ i, size n i (ω T) = n) ∧ (∀ t < T, ¬ ∃ i, size n i (ω t) = n) ∧
        (1 - κ) * numOpinions n c₀ ≤ numOpinions n (ω ⌊(1 - ε) * T⌋₊) ∧
        numOpinions n (ω ⌊(1 - ε) * T⌋₊) ≤ numOpinions n c₀ ∧
        ∀ i, size n i (ω ⌊(1 - ε) * T⌋₊) < J} ⊆ E1 ∪ E2 ∪ E3 ∪ N := by
    intro ω hbad
    by_contra hgood
    simp only [Set.mem_union, not_or] at hgood
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hgood
    simp only [E1, E2, E3, N, Set.mem_ofPred_eq, not_exists, not_le, not_forall, not_not,
      exists_prop] at h1 h2 h3 h4
    obtain ⟨h0, hmono⟩ := h4
    obtain ⟨t₁, ht₁x, ht₁⟩ := h3
    have hex : ∃ T, ∃ i, size n i (ω T) = n := ⟨t₁, ht₁⟩
    set T := Nat.find hex
    have hTx : (T : ℝ) ≤ x := le_trans (by exact_mod_cast Nat.find_min' hex ht₁) ht₁x
    set s := ⌊(1 - ε) * (T : ℝ)⌋₊
    have hsH : s ≤ H := hx T hTx
    have hsmall : ∀ t ≤ H, ∀ i, size n i (ω t) < J := fun t ht i => Nat.lt_of_not_le fun h => h1 i t ⟨ht, h⟩
    have hbelow : ∀ t ≤ H, below J t ω = 1 := fun t ht =>
      below_eq_one fun r hr => hsmall r (hr.trans ht)
    -- Opinions whose chosen holder never switched survive.
    set U := S0.filter fun i => ∀ t < H, ω (t + 1) (chosenHolder n c₀ i) = ω t (chosenHolder n c₀ i)
    set C := S0.filter fun i => ¬ ∀ t < H, ω (t + 1) (chosenHolder n c₀ i) = ω t (chosenHolder n c₀ i)
    have hUC : U.card + C.card = S0.card := Finset.card_filter_add_card_filter_not (s := S0) _
    have hU : U.card ≤ numOpinions n (ω s) := by
      refine Finset.card_le_card fun i hi => ?_
      rw [Finset.mem_filter] at hi
      obtain ⟨hiS, hstay⟩ := hi
      have hpos : 0 < size n i c₀ := (Finset.mem_filter.1 hiS).2
      have hhold : ∀ t ≤ H, ω t (chosenHolder n c₀ i) = i := by
        intro t ht
        induction t with
        | zero => rw [h0]; exact chosenHolder_spec n c₀ hpos
        | succ t ih => rw [hstay t (by omega)]; exact ih (by omega)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.card_pos.2 ⟨chosenHolder n c₀ i, by simp [hhold s hsH]⟩
    have hC : (C.card : ℝ) ≤ B ω := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      calc ∑ i ∈ C, (1 : ℝ) ≤ ∑ i ∈ C, ∑ t ∈ Finset.range H, sw i t ω := by
            refine Finset.sum_le_sum fun i hi => ?_
            obtain ⟨t, ht, hne⟩ : ∃ t < H, ω (t + 1) (chosenHolder n c₀ i) ≠ ω t (chosenHolder n c₀ i) := by
              have := (Finset.mem_filter.1 hi).2
              push Not at this
              exact this
            have hterm : sw i t ω = 1 := by
              simp only [hsw, hbelow t ht.le, hne, ↓reduceIte, mul_one]
            rw [← hterm]
            exact Finset.single_le_sum (f := fun t => sw i t ω) (fun r _ => hsw0 i r ω)
              (Finset.mem_range.2 ht)
        _ ≤ B ω := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => Finset.sum_nonneg fun t _ => hsw0 i t ω
    apply hbad
    refine ⟨T, Nat.find_spec hex, fun t ht => Nat.find_min hex ht, ?_, ?_, fun i => hsmall s hsH i⟩
    · rw [hS0]
      have hUR : (U.card : ℝ) + C.card = S0.card := by exact_mod_cast hUC
      have hUs : (U.card : ℝ) ≤ numOpinions n (ω s) := by exact_mod_cast hU
      nlinarith
    · have hanti : Antitone fun t => numOpinions n (ω t) := antitone_nat_of_succ_le hmono
      have := hanti (Nat.zero_le s)
      simp only at this
      rwa [h0] at this
  calc μ.real _ ≤ μ.real (E1 ∪ E2 ∪ E3 ∪ N) := measureReal_mono hsub
    _ ≤ μ.real E1 + μ.real E2 + μ.real E3 + μ.real N := by
        refine (measureReal_union_le _ _).trans ?_
        gcongr
        refine (measureReal_union_le _ _).trans ?_
        gcongr
        exact measureReal_union_le _ _
    _ ≤ μ.real E1 + H * e / κ + μ.real E3 + 0 := by rw [hnull]; gcongr
    _ = _ := by rw [he]; field_simp; ring

end ReportFacts.TwoChoices

namespace ReportFacts

open TwoChoices

/-- **Corollary `cor:diversity` (Diversity survives), explicit form.** Fix `ε ∈ (0,1)`. There is `R > 0` such that
for every `κ > 0` there are `η > 0` and `n₀` with the following property. For `n ≥ n₀` and every start whose groups
all have at most `η·log n` holders, except with probability at most `κ`: consensus is reached at a first time `T`,
and at time `⌊(1-ε)·T⌋` the number of opinions `𝒩` satisfies `(1-κ)·𝒩_0 ≤ 𝒩 ≤ 𝒩_0` (so `𝒩/𝒩_0` is within `κ`
of `1`) and every group has fewer than `R·log n + 1` holders.

Since `κ` is arbitrary and `o(log n)` initial sizes are eventually below `η·log n`, this gives the report's
statement: `𝒩_{⌊(1-ε)T⌋}/𝒩_0 → 1` in probability, and every group has `O(log n)` holders at that time with
probability tending to one.

Theorem `thm:lower` is used through `lower_bound_twoChoices` and `eq:collision-mean` through `collision_mean`.
The hypothesis `hmain` is the uniform upper bound of Theorem `thm:main` (its first display), exactly as stated
there: for every `ε > 0` there is `c_ε > 0` such that for all large `n`,
`sup_c ℙ_c(T > (π²/4 + ε)·n/log n) ≤ n^{-c_ε}`. Here `T > x` means that no round `t ≤ x` is at consensus. -/
theorem diversity
    (hmain : ∀ ε : ℝ, 0 < ε → ∃ cε : ℝ, 0 < cε ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c₀ : Config n,
      (chain n c₀).real {ω | ∀ t : ℕ, (t : ℝ) ≤ (π ^ 2 / 4 + ε) * n / log n → ¬ ∃ i, size n i (ω t) = n}
        ≤ (n : ℝ) ^ (-cε))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ κ : ℝ, 0 < κ → ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n],
      ∀ c₀ : Config n, (∀ i, (size n i c₀ : ℝ) ≤ η * log n) →
      (chain n c₀).real {ω | ¬ ∃ T : ℕ, (∃ i, size n i (ω T) = n) ∧ (∀ t < T, ¬ ∃ i, size n i (ω t) = n) ∧
        (1 - κ) * numOpinions n c₀ ≤ numOpinions n (ω ⌊(1 - ε) * T⌋₊) ∧
        numOpinions n (ω ⌊(1 - ε) * T⌋₊) ≤ numOpinions n c₀ ∧
        ∀ i, (size n i (ω ⌊(1 - ε) * T⌋₊) : ℝ) < R * log n + 1} ≤ κ := by
  have hpi2 : 0 < π ^ 2 := by positivity
  set c : ℝ := (1 - ε / 2) * (π ^ 2 / 4) with hcdef
  have hε2 : 0 < 1 - ε / 2 := by linarith
  have hc : 0 < c := by rw [hcdef]; positivity
  set g : ℝ := π ^ 2 / (4 * c) - 1 with hgdef
  have hg4 : π ^ 2 / (4 * c) = 1 / (1 - ε / 2) := by
    rw [hcdef]; have : 1 - ε / 2 ≠ 0 := by linarith
    field_simp
  have hg : 0 < g := by
    rw [hgdef, hg4, sub_pos, lt_div_iff₀ (by linarith)]; linarith
  set R : ℝ := max 1 (3 * π ^ 2 / (4 * c ^ 2 * g)) with hRdef
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hRg : 3 * π ^ 2 ≤ R * (4 * c ^ 2) * g := by
    have h := le_max_right 1 (3 * π ^ 2 / (4 * c ^ 2 * g))
    rw [← hRdef, div_le_iff₀ (by positivity)] at h
    linarith
  obtain ⟨η₁, hη₁, n₁, hLB⟩ := lower_bound_twoChoices hc (show 0 < g / 3 by positivity)
  set ε' : ℝ := ε * π ^ 2 / 16 with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨cε, hcε, n₂, hup⟩ := hmain ε' hε'
  refine ⟨R, hR0, fun κ hκ => ?_⟩
  set E : ℝ := exp (3 * c * (R + 1)) with hEdef
  have hE : 0 < E := exp_pos _
  set η : ℝ := min η₁ (κ ^ 2 / (3 * c * E)) with hηdef
  have hη : 0 < η := lt_min hη₁ (by positivity)
  refine ⟨η, hη, ?_⟩
  -- The eventual facts about `n`.
  have hF1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hF2 : ∀ᶠ n : ℕ in Filter.atTop, R * log n ≤ n := by
    have h := Real.isLittleO_log_id_atTop.bound (show 0 < 1 / R by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h, hF1] with n hn hn1
    simp only [Real.norm_eq_abs, id] at hn
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (Nat.cast_nonneg _)] at hn
    have := mul_le_mul_of_nonneg_left hn hR0.le
    rwa [← mul_assoc, mul_one_div_cancel hR0.ne', one_mul] at this
  have hpow : ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-a) ≤ κ / 3 := fun a ha =>
    (((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_le_nhds (show (0 : ℝ) < κ / 3 by positivity)))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (hF1.and (hF2.and ((hpow (g / 3) (by positivity)).and
    ((hpow cε hcε).and ((Filter.eventually_ge_atTop n₁).and (Filter.eventually_ge_atTop n₂))))))
  refine ⟨n₀, fun n hn _ c₀ hc₀ => ?_⟩
  obtain ⟨hlog1, hRlog, hp1, hp2, hn₁, hn₂⟩ := hn₀ n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  set L := log (n : ℝ) with hLdef
  have hL0 : 0 < L := by linarith
  set J : ℕ := ⌈R * L⌉₊ with hJdef
  set H : ℕ := ⌊c * n / L⌋₊ with hHdef
  set x : ℝ := (π ^ 2 / 4 + ε') * n / L with hxdef
  have hJge : R * L ≤ J := Nat.le_ceil _
  have hJle : (J : ℝ) ≤ R * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hHle : (H : ℝ) ≤ c * n / L := Nat.floor_le (by positivity)
  -- `⌊(1-ε)T⌋ ≤ H` whenever `T ≤ x`.
  have hx : ∀ T : ℕ, (T : ℝ) ≤ x → ⌊(1 - ε) * T⌋₊ ≤ H := by
    intro T hT
    refine Nat.floor_mono ?_
    have hgap : (1 - ε) * (π ^ 2 / 4 + ε') ≤ c := by
      have : c - (1 - ε) * (π ^ 2 / 4 + ε') = π ^ 2 * (ε + ε ^ 2) / 16 := by
        rw [hcdef, hε'def]; ring
      have : 0 ≤ π ^ 2 * (ε + ε ^ 2) / 16 := by positivity
      linarith
    have hnL : 0 ≤ (n : ℝ) / L := by positivity
    calc (1 - ε) * (T : ℝ) ≤ (1 - ε) * x := mul_le_mul_of_nonneg_left hT (by linarith)
      _ = ((1 - ε) * (π ^ 2 / 4 + ε')) * (n / L) := by rw [hxdef]; ring
      _ ≤ c * (n / L) := mul_le_mul_of_nonneg_right hgap hnL
      _ = c * n / L := by ring
  have hcore := diversity_core n c₀ (J := J) hκ hx
  -- First term: Theorem `thm:lower` with target `J`.
  have hT1 : (chain n c₀).real {ω | ∃ i, ∃ t ≤ H, J ≤ size n i (ω t)} ≤ κ / 3 := by
    have hJlog : L ≤ J := le_trans (by nlinarith) hJge
    have hJn : J ≤ n := Nat.ceil_le.2 hRlog
    have h := hLB n hn₁ J H hJlog hJn hHle c₀ Finset.univ fun i _ => (hc₀ i).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hL0.le)
    have hJpos : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJge
    have hfrac : π ^ 2 * L / (4 * c ^ 2 * J) ≤ g / 3 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : g / 3 * (4 * c ^ 2) * (R * L) ≤ g / 3 * (4 * c ^ 2 * J) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hJge (by positivity)) (by positivity)
      have h2 : π ^ 2 * L ≤ g / 3 * (4 * c ^ 2) * (R * L) := by
        have : g / 3 * (4 * c ^ 2) * (R * L) = (R * (4 * c ^ 2) * g) / 3 * L := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) hL0.le
      linarith
    have hexp : 1 - π ^ 2 / (4 * c) + π ^ 2 * L / (4 * c ^ 2 * J) + g / 3 ≤ -(g / 3) := by
      rw [hgdef] at hfrac ⊢; linarith
    refine le_trans (measureReal_mono ?_) (h.trans ((Real.rpow_le_rpow_of_exponent_le hn1R hexp).trans hp1))
    rintro ω ⟨i, t, ht, hi⟩
    exact ⟨i, Finset.mem_univ _, t, ht, hi⟩
  -- Second term: the switches.
  have hT2 : H * exp (3 * J * H / n) * collision n c₀ / (n * κ) ≤ κ / 3 := by
    have hD : collision n c₀ ≤ η * L := collision_le_of_lt (B := η * L) hc₀
    have hD0 : 0 ≤ collision n c₀ := collision_nonneg n c₀
    have hJH : (J : ℝ) * H ≤ c * n * (R + 1) := by
      calc (J : ℝ) * H ≤ (R * L + 1) * (c * n / L) :=
            mul_le_mul hJle hHle (Nat.cast_nonneg _) (by positivity)
        _ = c * n * (R + 1 / L) := by field_simp
        _ ≤ c * n * (R + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hlog1
            linarith
    have hexpb : exp (3 * J * H / n) ≤ E := by
      rw [hEdef]; refine exp_le_exp.2 ?_
      rw [div_le_iff₀ hnR]; nlinarith
    have hnum : (H : ℝ) * exp (3 * J * H / n) * collision n c₀ ≤ (c * n / L) * E * (η * L) :=
      mul_le_mul (mul_le_mul hHle hexpb (exp_pos _).le (by positivity)) hD hD0 (by positivity)
    have hsimp : (c * n / L) * E * (η * L) = c * E * η * n := by field_simp
    have hηb : c * E * η ≤ κ ^ 2 / 3 := by
      have := min_le_right η₁ (κ ^ 2 / (3 * c * E))
      rw [← hηdef, le_div_iff₀ (by positivity)] at this
      linarith
    rw [div_le_iff₀ (by positivity)]
    calc (H : ℝ) * exp (3 * J * H / n) * collision n c₀ ≤ c * E * η * n := hnum.trans hsimp.le
      _ ≤ κ ^ 2 / 3 * n := mul_le_mul_of_nonneg_right hηb hnR.le
      _ = κ / 3 * (n * κ) := by ring
  -- Third term: the uniform upper bound of Theorem `thm:main`.
  have hT3 : (chain n c₀).real {ω | ∀ t : ℕ, (t : ℝ) ≤ x → ¬ ∃ i, size n i (ω t) = n} ≤ κ / 3 :=
    (hup n hn₂ c₀).trans hp2
  refine le_trans (measureReal_mono ?_) (hcore.trans (by linarith))
  intro ω hω hgood
  apply hω
  obtain ⟨T, h1, h2, h3, h4, h5⟩ := hgood
  refine ⟨T, h1, h2, h3, h4, fun i => ?_⟩
  have := h5 i
  have h' : (size n i (ω ⌊(1 - ε) * T⌋₊) : ℝ) < J := by exact_mod_cast this
  linarith

/-- **Corollary `cor:diversity` in the report's form.** For starts `c₀(n)` on `n+1` agents whose largest group has
`o(log n)` holders (for every `η > 0`, eventually all groups have at most `η·log n` holders), and with `hmain` the
uniform upper bound of Theorem `thm:main` as in `diversity`: there is `R` (depending only on `ε`) such that for
every `κ > 0` the probability that the following fails tends to `0`: consensus is reached at a first time `T`, and
at time `⌊(1-ε)·T⌋` we have `|𝒩/𝒩_0 - 1| ≤ κ` and every group has fewer than `R·log n + 1` holders. That is,
`𝒩_{⌊(1-ε)T⌋}/𝒩_0 → 1` in probability, and with probability tending to one every group has `O(log n)` holders. -/
theorem diversity_tendsto
    (hmain : ∀ ε : ℝ, 0 < ε → ∃ cε : ℝ, 0 < cε ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c₀ : Config n,
      (chain n c₀).real {ω | ∀ t : ℕ, (t : ℝ) ≤ (π ^ 2 / 4 + ε) * n / log n → ¬ ∃ i, size n i (ω t) = n}
        ≤ (n : ℝ) ^ (-cε))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ c₀ : ∀ n : ℕ, Config (n + 1),
      (∀ η : ℝ, 0 < η → ∀ᶠ n in Filter.atTop, ∀ i, (size (n + 1) i (c₀ n) : ℝ) ≤ η * log ((n + 1 : ℕ) : ℝ)) →
      ∀ κ : ℝ, 0 < κ → Filter.Tendsto (fun n => (chain (n + 1) (c₀ n)).real {ω | ¬ ∃ T : ℕ,
        (∃ i, size (n + 1) i (ω T) = n + 1) ∧ (∀ t < T, ¬ ∃ i, size (n + 1) i (ω t) = n + 1) ∧
        (1 - κ) * numOpinions (n + 1) (c₀ n) ≤ numOpinions (n + 1) (ω ⌊(1 - ε) * T⌋₊) ∧
        numOpinions (n + 1) (ω ⌊(1 - ε) * T⌋₊) ≤ numOpinions (n + 1) (c₀ n) ∧
        ∀ i, (size (n + 1) i (ω ⌊(1 - ε) * T⌋₊) : ℝ) < R * log ((n + 1 : ℕ) : ℝ) + 1}) Filter.atTop (nhds 0) := by
  obtain ⟨R, hR, hdiv⟩ := diversity hmain hε0 hε1
  refine ⟨R, hR, fun c₀ hsmall κ hκ => ?_⟩
  rw [tendsto_order]
  refine ⟨fun a ha => Filter.Eventually.of_forall fun n => lt_of_lt_of_le ha measureReal_nonneg,
    fun a ha => ?_⟩
  set κ' := min κ (a / 2) with hκ'def
  have hκ' : 0 < κ' := lt_min hκ (by positivity)
  obtain ⟨η, hη, n₀, h⟩ := hdiv κ' hκ'
  filter_upwards [hsmall η hη, Filter.eventually_ge_atTop n₀] with n hn hn₀
  refine lt_of_le_of_lt (le_trans (measureReal_mono ?_) (h (n + 1) (by omega) (c₀ n) hn))
    (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  intro ω hω hgood
  apply hω
  obtain ⟨T, h1, h2, h3, h4, h5⟩ := hgood
  refine ⟨T, h1, h2, le_trans ?_ h3, h4, h5⟩
  exact mul_le_mul_of_nonneg_right (by linarith [min_le_left κ (a / 2)]) (Nat.cast_nonneg _)

end ReportFacts

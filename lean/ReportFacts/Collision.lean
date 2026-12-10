import ReportFacts.Witness

/-!
# The mean of the collision statistic (`eq:collision-mean`)

For the 2-Choices chain and a target `J`,

`𝔼[D_t·𝟙{t < T_J}] ≤ e^{3Jt/n}·D_0`,

where `D_t = n⁻¹∑_k N_k(t)²` and `𝟙{t < T_J}` means that every group stayed below `J` up to time `t`.

The proof is the report's (Appendix, paragraph "The mean of the collision statistic"). One round:
`𝔼∑_k N_k'² = ∑_k m_k² + ∑_v (1 - ∑_k p_{v,k}²)`, where `p_{v,k}` is the probability that agent `v` takes
label `k` and `m_k = ∑_v p_{v,k}` is the new mean of group `k`. Before `T_J`, `0 ≤ m_k ≤ N_k·(1+J/n)`, and
`1 - ∑_k p_{v,k}² ≤ 2·(1 - p_{v,C(v)}) ≤ 2D/n`. So `𝔼[D'] ≤ ((1+J/n)² + 2/n)·D ≤ e^{3J/n}·D`.
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts.TwoChoices

variable (n : ℕ) [NeZero n]

/-- Two different agents draw independent pairs. -/
lemma integral_two_agents {v w : Fin n} (hvw : v ≠ w) (g h : Fin n × Fin n → ℝ) :
    ∫ σ, g (σ v) * h (σ w) ∂(sampleLaw n) = (∫ p, g p ∂(pairLaw n)) * ∫ p, h p ∂(pairLaw n) := by
  classical
  set f : Fin n → Fin n × Fin n → ℝ := fun i => if i = v then g else if i = w then h else fun _ => 1
  have hpt : ∀ σ : Samples n, g (σ v) * h (σ w) = ∏ i, f i (σ i) := by
    intro σ
    rw [Finset.prod_eq_mul v w hvw (fun c _ hc => by simp [f, hc.1, hc.2]) (by simp) (by simp)]
    simp [f, hvw.symm]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), sampleLaw,
    integral_fintype_prod_eq_prod f,
    Finset.prod_eq_mul v w hvw (fun c _ hc => by simp [f, hc.1, hc.2]) (by simp) (by simp)]
  simp [f, hvw.symm]

/-- `p_{v,k}`: the probability that agent `v` takes label `k` in one round. -/
noncomputable def lp (c : Config n) (v k : Fin n) : ℝ := (pairLaw n).real (lab n c v ⁻¹' {k})

omit [NeZero n] in
lemma sizes_sq_eq (u : Config n) :
    (∑ k, (size n k u : ℝ) ^ 2) = ∑ v, ∑ w, if u v = u w then (1 : ℝ) else 0 := by
  have h := card_agree n u
  have h2 : ((Finset.univ.filter fun p : Fin n × Fin n => u p.1 = u p.2).card : ℝ)
      = ∑ p : Fin n × Fin n, if u p.1 = u p.2 then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [Fintype.sum_prod_type] at h2
  rw [← h2, h]
  push_cast
  rfl

omit [NeZero n] in
lemma integral_indicator_lab (c : Config n) (v k : Fin n) :
    ∫ p, (if lab n c v p = k then (1 : ℝ) else 0) ∂(pairLaw n) = lp n c v k := by
  rw [lp, ← integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  by_cases h : lab n c v p = k <;> simp [Set.indicator, h]

lemma lp_sum (c : Config n) (v : Fin n) : ∑ k, lp n c v k = 1 := by
  simp only [← integral_indicator_lab]
  rw [← integral_finsetSum _ fun k _ => Integrable.of_finite]
  have : ∀ p, ∑ k, (if lab n c v p = k then (1 : ℝ) else 0) = 1 := fun p => by
    rw [Finset.sum_ite_eq]; simp
  simp [this]

omit [NeZero n] in
lemma lp_nonneg (c : Config n) (v k : Fin n) : 0 ≤ lp n c v k := measureReal_nonneg

/-- The expected number of agreeing ordered pairs. -/
lemma integral_agree (c : Config n) (v w : Fin n) :
    ∫ σ, (if update n c σ v = update n c σ w then (1 : ℝ) else 0) ∂(sampleLaw n)
      = (∑ k, lp n c v k * lp n c w k) + if v = w then 1 - ∑ k, lp n c v k ^ 2 else 0 := by
  by_cases hvw : v = w
  · subst hvw
    simp only [ite_true, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp [sq]
  · simp only [hvw, ite_false, add_zero]
    have hpt : ∀ σ : Samples n, (if update n c σ v = update n c σ w then (1 : ℝ) else 0)
        = ∑ k, (if lab n c v (σ v) = k then (1 : ℝ) else 0) * (if lab n c w (σ w) = k then 1 else 0) := by
      intro σ
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
      exact if_congr ⟨Eq.symm, Eq.symm⟩ rfl rfl
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_finsetSum _ fun k _ => Integrable.of_finite]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_two_agents n hvw (fun p => if lab n c v p = k then (1 : ℝ) else 0)
      (fun p => if lab n c w p = k then (1 : ℝ) else 0), integral_indicator_lab, integral_indicator_lab]

omit [NeZero n] in
lemma collision_nonneg (c : Config n) : 0 ≤ collision n c :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- The new mean of group `k`: `m_k = N_k·(1 - D/n) + N_k²/n`. -/
lemma lp_sum_agents (c : Config n) (k : Fin n) :
    ∑ v, lp n c v k = (size n k c : ℝ) * (1 - collision n c / n) + (size n k c : ℝ) ^ 2 / n := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hpt : ∀ v, lp n c v k = if c v = k then 1 - collision n c / n + ((size n k c : ℝ) / n) ^ 2
      else ((size n k c : ℝ) / n) ^ 2 := by
    intro v
    split_ifs with h
    · exact lab_prob_in n c v k h
    · exact lab_prob_out n c v k h
  have hcard : ((Finset.univ.filter fun v => ¬ c v = k).card : ℝ) = n - size n k c := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun v => c v = k)
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast this
  rw [Finset.sum_congr rfl fun v _ => hpt v, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, hcard]
  change (size n k c : ℝ) * _ + _ = _
  field_simp
  ring

/-- Before `T_J` each group grows in mean by a factor at most `1 + J/n`. -/
lemma lp_sum_agents_le (c : Config n) (k : Fin n) {J : ℕ} (hJ : size n k c ≤ J) :
    (∑ v, lp n c v k) ^ 2 ≤ ((1 + J / n) * size n k c) ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h0 : 0 ≤ ∑ v, lp n c v k := Finset.sum_nonneg fun v _ => lp_nonneg n c v k
  have hx : (0 : ℝ) ≤ size n k c := Nat.cast_nonneg _
  have hxJ : (size n k c : ℝ) ≤ J := by exact_mod_cast hJ
  have hD : 0 ≤ collision n c / n := div_nonneg (collision_nonneg n c) hn.le
  have hle : ∑ v, lp n c v k ≤ (1 + J / n) * size n k c := by
    rw [lp_sum_agents]
    have : (size n k c : ℝ) ^ 2 / n ≤ J / n * size n k c := by
      rw [div_mul_eq_mul_div, sq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxJ hx) hn.le
    nlinarith
  exact pow_le_pow_left₀ h0 hle 2

/-- Each agent adds at most twice its switch probability, which is at most `D/n`. -/
lemma one_sub_lp_sq_le (c : Config n) (v : Fin n) :
    1 - ∑ k, lp n c v k ^ 2 ≤ 2 * (collision n c / n) := by
  have hp := lab_prob_in n c v (c v) rfl
  have hsingle : lp n c v (c v) ^ 2 ≤ ∑ k, lp n c v k ^ 2 :=
    Finset.single_le_sum (f := fun k => lp n c v k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ _)
  have hx : 0 ≤ ((size n (c v) c : ℝ) / n) ^ 2 := sq_nonneg _
  have h1 : 1 - lp n c v (c v) ^ 2 ≤ 2 * (1 - lp n c v (c v)) := by
    nlinarith [sq_nonneg (1 - lp n c v (c v))]
  have h2 : 1 - lp n c v (c v) ≤ collision n c / n := by
    rw [lp, hp]; linarith
  linarith

omit [NeZero n] in
lemma size_pos (c : Config n) (v : Fin n) : 1 ≤ size n (c v) c :=
  Finset.card_pos.2 ⟨v, by simp⟩

/-- The exact second moment: `𝔼∑_k N_k'² = ∑_k m_k² + ∑_v (1 - ∑_k p_{v,k}²)`. -/
lemma integral_sizes_sq (c : Config n) :
    ∫ σ, (∑ k, (size n k (update n c σ) : ℝ) ^ 2) ∂(sampleLaw n)
      = ∑ k, (∑ v, lp n c v k) ^ 2 + ∑ v, (1 - ∑ k, lp n c v k ^ 2) := by
  have h1 : ∀ σ : Samples n, (∑ k, (size n k (update n c σ) : ℝ) ^ 2)
      = ∑ v, ∑ w, if update n c σ v = update n c σ w then (1 : ℝ) else 0 :=
    fun σ => sizes_sq_eq n _
  rw [integral_congr_ae (Filter.Eventually.of_forall h1),
    integral_finsetSum _ fun _ _ => Integrable.of_finite]
  rw [Finset.sum_congr rfl fun v _ => integral_finsetSum _ fun _ _ => Integrable.of_finite]
  simp only [integral_agree, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  calc ∑ v, ∑ w, ∑ k, lp n c v k * lp n c w k = ∑ v, ∑ k, ∑ w, lp n c v k * lp n c w k :=
        Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ k, ∑ v, ∑ w, lp n c v k * lp n c w k := Finset.sum_comm
    _ = _ := by simp only [sq, Finset.sum_mul_sum]

/-- **One round of `eq:collision-mean`.** If every group has fewer than `J` holders, then
`𝔼[D'] ≤ ((1+J/n)² + 2/n)·D ≤ e^{3J/n}·D`. -/
theorem step_collision_le (c : Config n) {J : ℕ} (hlt : ∀ i, size n i c < J) :
    ∫ σ, collision n (update n c σ) ∂(sampleLaw n) ≤ exp (3 * J / n) * collision n c := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hJ2 : (2 : ℝ) ≤ J := by
    have := (size_pos n c ⟨0, Nat.pos_of_neZero n⟩).trans_lt (hlt _)
    exact_mod_cast this
  set D := collision n c
  have hD : 0 ≤ D := collision_nonneg n c
  have hE := integral_sizes_sq n c
  have hsq : ∑ k, (size n k c : ℝ) ^ 2 = n * D := by
    simp only [D, collision]; field_simp
  have hbound : ∫ σ, (∑ k, (size n k (update n c σ) : ℝ) ^ 2) ∂(sampleLaw n)
      ≤ (1 + J / n) ^ 2 * (n * D) + 2 * D := by
    rw [hE]
    have hA : ∑ k, (∑ v, lp n c v k) ^ 2 ≤ (1 + J / n) ^ 2 * (n * D) := by
      rw [← hsq, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => (lp_sum_agents_le n c k (hlt k).le).trans_eq (by ring)
    have hB : ∑ v, (1 - ∑ k, lp n c v k ^ 2) ≤ 2 * D := by
      calc ∑ v, (1 - ∑ k, lp n c v k ^ 2) ≤ ∑ _v : Fin n, 2 * (D / n) :=
            Finset.sum_le_sum fun v _ => one_sub_lp_sq_le n c v
        _ = 2 * D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    linarith
  have hcoll : ∀ σ, collision n (update n c σ) = (∑ k, (size n k (update n c σ) : ℝ) ^ 2) / n :=
    fun σ => rfl
  simp only [hcoll]
  rw [integral_div]
  -- `(1+a)² + 2/n ≤ e^{3a}` with `a = J/n ≥ 2/n`.
  set a := (J : ℝ) / n
  have ha : 2 / n ≤ a := div_le_div_of_nonneg_right hJ2 hn.le
  have ha0 : 0 ≤ a := by positivity
  have hexp : (1 + a) ^ 2 + 2 / n ≤ exp (3 * J / n) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 3 * a by positivity)
    rw [show 3 * (J : ℝ) / n = 3 * a by simp only [a]; ring]
    nlinarith
  calc (∫ σ, (∑ k, (size n k (update n c σ) : ℝ) ^ 2) ∂(sampleLaw n)) / n
      ≤ ((1 + a) ^ 2 * (n * D) + 2 * D) / n := div_le_div_of_nonneg_right hbound hn.le
    _ = ((1 + a) ^ 2 + 2 / n) * D := by field_simp
    _ ≤ exp (3 * J / n) * D := mul_le_mul_of_nonneg_right hexp hD

variable {n}

open Classical in
/-- `𝟙{t < T_J}`: every group stayed below `J` at all times `s ≤ t`. -/
noncomputable def below (J t : ℕ) (ω : ℕ → Config n) : ℝ :=
  ∏ s ∈ Finset.range (t + 1), if ∀ i, size n i (ω s) < J then 1 else 0

omit [NeZero n] in
lemma below_mem (J t : ℕ) (ω : ℕ → Config n) : 0 ≤ below J t ω ∧ below J t ω ≤ 1 := by
  classical
  unfold below
  exact ⟨Finset.prod_nonneg fun s _ => by split_ifs <;> norm_num,
    Finset.prod_le_one₀ (fun s _ => by split_ifs <;> norm_num) fun s _ => by split_ifs <;> norm_num⟩

omit [NeZero n] in
lemma below_succ (J t : ℕ) (ω : ℕ → Config n) : below J (t + 1) ω ≤ below J t ω := by
  classical
  unfold below
  rw [Finset.prod_range_succ]
  have h0 : 0 ≤ ∏ s ∈ Finset.range (t + 1), (if ∀ i, size n i (ω s) < J then (1 : ℝ) else 0) :=
    Finset.prod_nonneg fun s _ => by split_ifs <;> norm_num
  split_ifs <;> nlinarith

omit [NeZero n] in
lemma lt_of_below {J t : ℕ} {ω : ℕ → Config n} (h : below J t ω ≠ 0) : ∀ i, size n i (ω t) < J := by
  classical
  unfold below at h
  by_contra hg
  exact h (Finset.prod_eq_zero (Finset.self_mem_range_succ t) (if_neg hg))

omit [NeZero n] in
lemma below_adapted (J t : ℕ) : StronglyMeasurable[hist n t] (below (n := n) J t) := by
  classical
  unfold below
  exact (Finset.measurable_fun_prod _ fun s hs =>
    coord_adapted n (fun c : Config n => if ∀ i, size n i c < J then (1 : ℝ) else 0)
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))).stronglyMeasurable

omit [NeZero n] in
/-- A bounded factor times a function of one coordinate is integrable. -/
lemma integrable_mul_coord {A : (ℕ → Config n) → ℝ} (hA : StronglyMeasurable A)
    (hA1 : ∀ ω, |A ω| ≤ 1) (F : Config n → ℝ) (s : ℕ) (μ : Measure (ℕ → Config n))
    [IsProbabilityMeasure μ] : Integrable (fun ω => A ω * F (ω s)) μ := by
  refine Integrable.of_bound (C := ∑ z, |F z|)
    (hA.mul (coord_measurable n F s).stronglyMeasurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hF : |F (ω s)| ≤ ∑ z, |F z| :=
    Finset.single_le_sum (f := fun z => |F z|) (fun z _ => abs_nonneg _) (Finset.mem_univ _)
  nlinarith [abs_nonneg (A ω), abs_nonneg (F (ω s)), hA1 ω]

/-- **`eq:collision-mean`.** For the 2-Choices chain from `c₀` and every target `J`:
`𝔼[D_t·𝟙{t < T_J}] ≤ e^{3Jt/n}·D_0`. -/
theorem collision_mean (c₀ : Config n) (J t : ℕ) :
    ∫ ω, below J t ω * collision n (ω t) ∂(chain n c₀) ≤ exp (3 * J * t / n) * collision n c₀ := by
  set μ := chain n c₀
  have hbabs : ∀ t ω, |below (n := n) J t ω| ≤ 1 := fun t ω => by
    rw [abs_of_nonneg (below_mem J t ω).1]; exact (below_mem J t ω).2
  have hbm : ∀ t, StronglyMeasurable (below (n := n) J t) := fun t =>
    (below_adapted J t).mono ((hist n).le t)
  induction t with
  | zero =>
    have hb : ∀ᵐ ω ∂μ, below J 0 ω * collision n (ω 0) ≤ collision n c₀ := by
      filter_upwards [chain_start n c₀] with ω hω
      rw [hω]
      nlinarith [(below_mem J 0 ω).2, collision_nonneg n c₀]
    calc ∫ ω, below J 0 ω * collision n (ω 0) ∂μ ≤ ∫ _ω, collision n c₀ ∂μ :=
          integral_mono_ae (integrable_mul_coord (hbm 0) (hbabs 0) (collision n) 0 μ) (integrable_const _) hb
      _ = _ := by simp
  | succ t ih =>
    set A := below (n := n) J t
    have hAm : StronglyMeasurable[hist n t] A := below_adapted J t
    set Y : (ℕ → Config n) → ℝ := fun ω => collision n (ω (t + 1))
    have hYint : Integrable Y μ := by
      simpa using integrable_mul_coord (A := fun _ => 1) stronglyMeasurable_const (by simp)
        (collision n) (t + 1) μ
    have hAYint : Integrable (A * Y) μ := integrable_mul_coord (hbm t) (hbabs t) (collision n) (t + 1) μ
    -- Killing at the target only lowers the nonnegative statistic.
    have hle1 : ∫ ω, below J (t + 1) ω * collision n (ω (t + 1)) ∂μ ≤ ∫ ω, (A * Y) ω ∂μ :=
      integral_mono (integrable_mul_coord (hbm (t + 1)) (hbabs (t + 1)) (collision n) (t + 1) μ) hAYint fun ω =>
        mul_le_mul_of_nonneg_right (below_succ J t ω) (collision_nonneg n _)
    -- Tower property and the Markov step.
    have htower : ∫ ω, (A * Y) ω ∂μ
        = ∫ ω, A ω * ∫ σ, collision n (update n (ω t) σ) ∂(sampleLaw n) ∂μ := by
      rw [← integral_condExp ((hist n).le t)]
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hAm hAYint hYint,
        chain_condExp_next n c₀ (collision n) t] with ω h1 h2
      rw [h1, Pi.mul_apply, h2]
    have hround : ∀ ω, A ω * ∫ σ, collision n (update n (ω t) σ) ∂(sampleLaw n)
        ≤ exp (3 * J / n) * (A ω * collision n (ω t)) := by
      intro ω
      by_cases hA0 : A ω = 0
      · simp [hA0]
      · rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (step_collision_le n (ω t) (lt_of_below hA0))
          (below_mem J t ω).1
    have hstep : ∫ ω, below J (t + 1) ω * collision n (ω (t + 1)) ∂μ
        ≤ exp (3 * J / n) * ∫ ω, below J t ω * collision n (ω t) ∂μ := by
      refine hle1.trans ?_
      rw [htower, ← integral_const_mul]
      exact integral_mono
        (integrable_mul_coord (hbm t) (hbabs t)
          (fun c => ∫ σ, collision n (update n c σ) ∂(sampleLaw n)) t μ)
        ((integrable_mul_coord (hbm t) (hbabs t) (collision n) t μ).const_mul _) hround
    calc _ ≤ exp (3 * J / n) * ∫ ω, below J t ω * collision n (ω t) ∂μ := hstep
      _ ≤ exp (3 * J / n) * (exp (3 * J * t / n) * collision n c₀) :=
          mul_le_mul_of_nonneg_left ih (exp_pos _).le
      _ = exp (3 * J * ↑(t + 1) / n) * collision n c₀ := by
          rw [← mul_assoc, ← exp_add]; push_cast; ring_nf

end ReportFacts.TwoChoices

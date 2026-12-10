import ReportFacts.WitnessStep

/-!
# Lemma `lem:witness` (Product bound) for the 2-Choices chain

Fix a target `J`, a horizon `H` and a schedule `d_t` with `d_t ≤ n` and `(J-1)² ≤ n·d_t`. Let `h_t(j)` be the
probability that the scalar chain with kernels `𝒦_t` started at `j` at time `t` avoids `J` through time `H`
(`avoid`, by backward recursion), and `p_i = 1 - h_0(k_i)`. For selected opinions `I` with `k_i ≤ N_i(0)`,

`ℙ(T_J > H and D_t ≤ d_t for all t ≤ H) ≤ ∏_{i∈I} (1 - p_i) ≤ e^{-∑ p_i}`.

The proof is the report's. The product `𝟙{no violation so far}·∏_i h_t(N_i(t))` is a supermartingale by
`step_prod_le`, it starts at most at `∏ h_0(k_i)`, and it ends at least at the indicator of the event.
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts.TwoChoices

variable (n : ℕ) [NeZero n]

/-- Given the history up to `t`, a function of the next configuration has conditional mean
`∫ F(update(C_t, σ)) dσ`. -/
lemma chain_condExp_next (c₀ : Config n) (F : Config n → ℝ) (t : ℕ) :
    (chain n c₀)[fun ω => F (ω (t + 1)) | hist n t]
      =ᵐ[chain n c₀] fun ω => ∫ σ, F (update n (ω t) σ) ∂(sampleLaw n) := by
  have hint : Integrable (fun ω : ℕ → Config n => F (ω (t + 1))) (chain n c₀) := by
    refine Integrable.of_bound (C := ∑ z, |F z|) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((Measurable.of_discrete (f := F)).comp
        (measurable_pi_apply (X := fun _ : ℕ => Config n) (t + 1))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun z => |F z|) (fun z _ => abs_nonneg _) (Finset.mem_univ _)
  have h := Kernel.condExp_traj (X := fun _ => Config n) (κ := roundKernel n) (x₀ := fun _ => c₀)
    (Nat.zero_le t) hint
  filter_upwards [h] with ω hω
  refine hω.trans ?_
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

omit [NeZero n] in
/-- A function of the configuration at time `s ≤ t` is `𝓕_t`-measurable. -/
lemma coord_adapted (G : Config n → ℝ) {s t : ℕ} (hst : s ≤ t) :
    Measurable[hist n t] fun ω : ℕ → Config n => G (ω s) := by
  have hcomp : (fun ω : ℕ → Config n => G (ω s))
      = (fun x : Π _ : Finset.Iic t, Config n => G (x ⟨s, Finset.mem_Iic.2 hst⟩))
        ∘ Preorder.frestrictLe t := rfl
  rw [hcomp, hist, Filtration.piLE_eq_comap_frestrictLe]
  exact Measurable.of_discrete.comp (comap_measurable _)

omit [NeZero n] in
lemma coord_measurable (G : Config n → ℝ) (s : ℕ) : Measurable fun ω : ℕ → Config n => G (ω s) :=
  (Measurable.of_discrete (f := G)).comp (measurable_pi_apply s)

variable {n} {J H : ℕ} {d : ℕ → ℝ}

/-- `h_t = avoid J H d (H - t)`: the scalar avoidance probability from time `t`. -/
noncomputable abbrev hW (J H : ℕ) (d : ℕ → ℝ) (t : ℕ) : ℕ → ℝ := avoid (n := n) J H d (H - t)

/-- No target crossing and no schedule violation at time `t`. -/
def Good (J : ℕ) (d : ℕ → ℝ) (t : ℕ) (c : Config n) : Prop :=
  (∀ i, size n i c < J) ∧ collision n c ≤ d t

open Classical in
/-- `𝟙{Good at all times s ≤ t}`, as a product. -/
noncomputable def alive (J : ℕ) (d : ℕ → ℝ) (t : ℕ) (ω : ℕ → Config n) : ℝ :=
  ∏ s ∈ Finset.range (t + 1), if Good J d s (ω s) then 1 else 0

lemma alive_mem (t : ℕ) (ω : ℕ → Config n) :
    0 ≤ alive J d t ω ∧ alive J d t ω ≤ 1 := by
  classical
  unfold alive
  refine ⟨Finset.prod_nonneg fun s _ => by split_ifs <;> norm_num,
    Finset.prod_le_one₀ (fun s _ => by split_ifs <;> norm_num) fun s _ => by split_ifs <;> norm_num⟩

lemma alive_succ (t : ℕ) (ω : ℕ → Config n) :
    alive J d (t + 1) ω ≤ alive J d t ω := by
  classical
  unfold alive
  rw [Finset.prod_range_succ]
  have h0 : 0 ≤ ∏ s ∈ Finset.range (t + 1), (if Good J d s (ω s) then (1 : ℝ) else 0) :=
    Finset.prod_nonneg fun s _ => by split_ifs <;> norm_num
  split_ifs <;> nlinarith

lemma good_of_alive {t : ℕ} {ω : ℕ → Config n} (h : alive J d t ω ≠ 0) : Good J d t (ω t) := by
  classical
  unfold alive at h
  by_contra hg
  apply h
  exact Finset.prod_eq_zero (Finset.self_mem_range_succ t) (if_neg hg)

lemma alive_eq_one {t : ℕ} {ω : ℕ → Config n} (h : ∀ s ≤ t, Good J d s (ω s)) : alive J d t ω = 1 := by
  classical
  unfold alive
  exact Finset.prod_eq_one fun s hs => if_pos (h s (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)))

lemma alive_adapted (t : ℕ) : StronglyMeasurable[hist n t] (alive (n := n) J d t) := by
  classical
  unfold alive
  exact (Finset.measurable_fun_prod _ fun s hs =>
    coord_adapted n (fun c : Config n => if Good J d s c then (1 : ℝ) else 0)
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))).stronglyMeasurable

/-- **Lemma `lem:witness` (Product bound).** For the 2-Choices chain from `c₀`, a target `J`, a horizon `H`,
a schedule `d` with `d_t ≤ n` and `(J-1)² ≤ n·d_t`, and selected opinions `I` with `k_i ≤ N_i(0)`:
`ℙ(T_J > H and D_t ≤ d_t for all t ≤ H) ≤ ∏_{i∈I} h_0(k_i)`, where `h_0(k)` is the probability that the
scalar chain with kernels `𝒦_t` from `k` avoids `J` within `H` steps. -/
theorem witness (c₀ : Config n) (hA : ∀ t, Admissible n J (d t)) (I : Finset (Fin n)) (k : Fin n → ℕ)
    (hk : ∀ i ∈ I, k i ≤ size n i c₀) :
    (chain n c₀).real {ω | ∀ t ≤ H, (∀ i, size n i (ω t) < J) ∧ collision n (ω t) ≤ d t}
      ≤ ∏ i ∈ I, hW (n := n) J H d 0 (k i) := by
  set μ := chain n c₀
  -- The killed product.
  set Φ : ℕ → Config n → ℝ := fun t c => ∏ i ∈ I, hW (n := n) J H d t (size n i c) with hΦ
  have hΦmem : ∀ t c, 0 ≤ Φ t c ∧ Φ t c ≤ 1 := fun t c =>
    ⟨Finset.prod_nonneg fun i _ => (avoid_mem hA _ _).1,
      Finset.prod_le_one₀ (fun i _ => (avoid_mem hA _ _).1) fun i _ => (avoid_mem hA _ _).2⟩
  set Pr : ℕ → (ℕ → Config n) → ℝ := fun t ω => alive J d t ω * Φ t (ω t) with hPi
  have hPimeas : ∀ t, StronglyMeasurable (Pr t) := fun t =>
    ((alive_adapted t).mono ((hist n).le t)).mul (coord_measurable n (Φ t) t).stronglyMeasurable
  have hPiint : ∀ t, Integrable (Pr t) μ := fun t => by
    refine Integrable.of_bound (hPimeas t).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => ?_)
    have h1 := alive_mem (J := J) (d := d) t ω
    have h2 := hΦmem t (ω t)
    rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
    nlinarith
  -- One step: `𝔼[Π_{t+1}] ≤ 𝔼[Π_t]` for `t < H`.
  have hstep : ∀ t, t < H → ∫ ω, Pr (t + 1) ω ∂μ ≤ ∫ ω, Pr t ω ∂μ := by
    intro t ht
    set A := alive (n := n) J d t
    set Y : (ℕ → Config n) → ℝ := fun ω => Φ (t + 1) (ω (t + 1))
    have hAm : StronglyMeasurable[hist n t] A := alive_adapted t
    have hYint : Integrable Y μ := by
      refine Integrable.of_bound (coord_measurable n (Φ (t + 1)) (t + 1)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (hΦmem _ _).1]; exact (hΦmem _ _).2
    have hAYint : Integrable (A * Y) μ := by
      refine Integrable.of_bound ((hAm.mono ((hist n).le t)).mul
        (coord_measurable n (Φ (t + 1)) (t + 1)).stronglyMeasurable).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => ?_)
      have h1 := alive_mem (J := J) (d := d) t ω
      have h2 := hΦmem (t + 1) (ω (t + 1))
      simp only [Pi.mul_apply, Y]
      rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
      nlinarith
    -- `Π_{t+1} ≤ A_t·Y`.
    have hle1 : ∫ ω, Pr (t + 1) ω ∂μ ≤ ∫ ω, (A * Y) ω ∂μ := by
      refine integral_mono (hPiint _) hAYint fun ω => ?_
      simp only [hPi, Pi.mul_apply, Y, A]
      exact mul_le_mul_of_nonneg_right (alive_succ t ω) (hΦmem _ _).1
    -- Tower property and the Markov step.
    have htower : ∫ ω, (A * Y) ω ∂μ
        = ∫ ω, A ω * ∫ σ, Φ (t + 1) (update n (ω t) σ) ∂(sampleLaw n) ∂μ := by
      rw [← integral_condExp ((hist n).le t)]
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hAm hAYint hYint,
        chain_condExp_next n c₀ (Φ (t + 1)) t] with ω h1 h2
      rw [h1, Pi.mul_apply, h2]
    -- The one-round inequality.
    have hround : ∀ ω, A ω * ∫ σ, Φ (t + 1) (update n (ω t) σ) ∂(sampleLaw n) ≤ Pr t ω := by
      intro ω
      by_cases hA0 : A ω = 0
      · simp only [hA0, zero_mul, hPi]
        exact mul_nonneg (alive_mem t ω).1 (hΦmem _ _).1
      · obtain ⟨hlt, hD⟩ := good_of_alive hA0
        refine mul_le_mul_of_nonneg_left ?_ (alive_mem t ω).1
        have hHt : H - t = (H - (t + 1)) + 1 := by omega
        have hdt : H - (H - (t + 1) + 1) = t := by omega
        have hsr := step_prod_le (hA t) (ω t) hlt hD I (avoid_antitone (H := H) hA (H - (t + 1)))
          (fun j => (avoid_mem (H := H) hA _ j).1) (fun j => (avoid_mem (H := H) hA _ j).2)
        refine hsr.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
        show _ = avoid J H d (H - t) (size n i (ω t))
        rw [hHt]
        simp only [avoid, if_pos (hlt i), hdt]
    rw [htower] at hle1
    exact hle1.trans (integral_mono (Integrable.of_bound (by
      exact ((hAm.mono ((hist n).le t)).mul (Measurable.stronglyMeasurable (by
        exact (Measurable.of_discrete (f := fun c : Config n =>
          ∫ σ, Φ (t + 1) (update n c σ) ∂(sampleLaw n))).comp
          (measurable_pi_apply (X := fun _ : ℕ => Config n) t)))).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun ω => by
        have h1 := alive_mem (J := J) (d := d) t ω
        have h2 : 0 ≤ ∫ σ, Φ (t + 1) (update n (ω t) σ) ∂(sampleLaw n) :=
          integral_nonneg fun σ => (hΦmem _ _).1
        have h3 : ∫ σ, Φ (t + 1) (update n (ω t) σ) ∂(sampleLaw n) ≤ 1 := by
          calc _ ≤ ∫ _σ, (1 : ℝ) ∂(sampleLaw n) :=
                integral_mono Integrable.of_finite (integrable_const _) fun σ => (hΦmem _ _).2
            _ = 1 := by simp
        rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2)]
        nlinarith)) (hPiint t) hround)
  -- Iterate down to time `0`.
  have hiter : ∀ t ≤ H, ∫ ω, Pr t ω ∂μ ≤ ∫ ω, Pr 0 ω ∂μ := by
    intro t ht
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact (hstep t (by omega)).trans (ih (by omega))
  -- The start.
  have hstart : ∫ ω, Pr 0 ω ∂μ ≤ ∏ i ∈ I, hW (n := n) J H d 0 (k i) := by
    have hb : ∀ᵐ ω ∂μ, Pr 0 ω ≤ ∏ i ∈ I, hW (n := n) J H d 0 (k i) := by
      filter_upwards [chain_start n c₀] with ω hω
      simp only [hPi, hΦ, hω]
      calc alive J d 0 ω * ∏ i ∈ I, hW (n := n) J H d 0 (size n i c₀)
          ≤ 1 * ∏ i ∈ I, hW (n := n) J H d 0 (size n i c₀) :=
            mul_le_mul_of_nonneg_right (alive_mem 0 ω).2 (hΦmem 0 c₀).1
        _ ≤ ∏ i ∈ I, hW (n := n) J H d 0 (k i) := by
            rw [one_mul]
            exact Finset.prod_le_prod₀ (fun i _ => (avoid_mem hA _ _).1)
              fun i hi => avoid_antitone hA _ (hk i hi)
    calc ∫ ω, Pr 0 ω ∂μ ≤ ∫ _ω, ∏ i ∈ I, hW (n := n) J H d 0 (k i) ∂μ :=
          integral_mono_ae (hPiint 0) (integrable_const _) hb
      _ = _ := by simp
  -- The end: the event lies below `Π_H`.
  set E := {ω : ℕ → Config n | ∀ t ≤ H, (∀ i, size n i (ω t) < J) ∧ collision n (ω t) ≤ d t}
  have hEmeas : MeasurableSet E := by
    have : E = ⋂ t ∈ Finset.range (H + 1), (fun ω : ℕ → Config n => ω t) ⁻¹'
        {c | (∀ i, size n i c < J) ∧ collision n c ≤ d t} := by
      ext ω; simp [E]
    rw [this]
    exact Finset.measurableSet_biInter _ fun t _ =>
      measurable_pi_apply t (DiscreteMeasurableSpace.forall_measurableSet _)
  have hend : μ.real E ≤ ∫ ω, Pr H ω ∂μ := by
    rw [← integral_indicator_one hEmeas]
    refine integral_mono ((integrable_const 1).indicator hEmeas) (hPiint H) fun ω => ?_
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      have hal : alive J d H ω = 1 := alive_eq_one fun s hs => hω s hs
      have hΦ1 : Φ H (ω H) = 1 := by
        simp only [hΦ]
        refine Finset.prod_eq_one fun i _ => ?_
        show avoid J H d (H - H) _ = 1
        rw [Nat.sub_self]
        simp only [avoid, if_pos ((hω H le_rfl).1 i)]
      simp only [hPi, hal, hΦ1, mul_one, le_refl]
    · rw [Set.indicator_of_notMem hω]
      exact mul_nonneg (alive_mem H ω).1 (hΦmem _ _).1
  exact hend.trans ((hiter H le_rfl).trans hstart)

/-- **Lemma `lem:witness`, exponential form.** With `p_i = 1 - h_0(k_i)`, the probability is at most
`e^{-∑_i p_i}`. -/
theorem witness_exp (c₀ : Config n) (hA : ∀ t, Admissible n J (d t)) (I : Finset (Fin n))
    (k : Fin n → ℕ) (hk : ∀ i ∈ I, k i ≤ size n i c₀) :
    (chain n c₀).real {ω | ∀ t ≤ H, (∀ i, size n i (ω t) < J) ∧ collision n (ω t) ≤ d t}
      ≤ exp (-∑ i ∈ I, (1 - hW (n := n) J H d 0 (k i))) := by
  refine (witness c₀ hA I k hk).trans ?_
  rw [← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => (avoid_mem hA _ _).1) fun i _ => ?_
  have := add_one_le_exp (-(1 - hW (n := n) J H d 0 (k i)))
  linarith

end ReportFacts.TwoChoices

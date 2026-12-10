import ReportFacts.QUpper.WitnessStepQ
import ReportFacts.QUpper.NormPersist
import ReportFacts.Witness

/-!
# Lemma `lem:witness` (Product bound) for the `q`-sample chain

Fix a target `J`, a horizon `H` and a schedule `d_t` with `d_t ≤ n^{q-1}`, `(J-1)^q ≤ n·d_t` and `J ≤ n`. Let
`h_t(j)` be the probability that the scalar chain with kernels `𝒦_t` started at `j` at time `t` avoids `J` through
time `H` (`avoidQ`, by backward recursion), and `p_i = 1 - h_0(k_i)`. For selected labels `I` with
`k_i ≤ N_i(0)`,

`ℙ(T_J > H and qcoll_t ≤ d_t for all t ≤ H) ≤ ∏_{i∈I} (1 - p_i) ≤ e^{-∑ p_i}`.

The proof is that of `Witness.lean`: the product `𝟙{no violation so far}·∏_i h_t(N_i(t))` is a supermartingale
by `step_prod_le_q`, it starts at most at `∏ h_0(k_i)`, and it ends at least at the indicator of the event.
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts.QSample

open TwoChoices (hist)

variable (n q : ℕ) [NeZero n] [NeZero q]

/-- Given the history up to `t`, a function of the next configuration has conditional mean
`∫ F(update(C_t, σ)) dσ`. -/
lemma chain_condExp_next_q (c₀ : Config n) (F : Config n → ℝ) (t : ℕ) :
    (chain n q c₀)[fun ω => F (ω (t + 1)) | hist n t]
      =ᵐ[chain n q c₀] fun ω => ∫ σ, F (update n q (ω t) σ) ∂(sampleLaw n q) := by
  rw [chain_eq]
  filter_upwards [GChain.condExp_next (stepKernel n q) c₀ F t] with ω hω
  rw [hω, integral_stepKernel]

variable {n q} {J H : ℕ} {d : ℕ → ℝ}

/-- `h_t = avoidQ J H d (H - t)`: the scalar avoidance probability from time `t`. -/
noncomputable abbrev hWQ (J H : ℕ) (d : ℕ → ℝ) (t : ℕ) : ℕ → ℝ := avoidQ (n := n) (q := q) J H d (H - t)

/-- No target crossing and no schedule violation at time `t`. -/
def GoodQ (J : ℕ) (d : ℕ → ℝ) (t : ℕ) (c : Config n) : Prop :=
  (∀ i, size n i c < J) ∧ qcoll n q c ≤ d t

open Classical in
/-- `𝟙{GoodQ (q := q) at all times s ≤ t}`, as a product. -/
noncomputable def aliveQ (J : ℕ) (d : ℕ → ℝ) (t : ℕ) (ω : ℕ → Config n) : ℝ :=
  ∏ s ∈ Finset.range (t + 1), if GoodQ (q := q) J d s (ω s) then 1 else 0

omit [NeZero n] [NeZero q] in
lemma aliveQ_mem (t : ℕ) (ω : ℕ → Config n) :
    0 ≤ aliveQ (q := q) J d t ω ∧ aliveQ (q := q) J d t ω ≤ 1 := by
  classical
  unfold aliveQ
  refine ⟨Finset.prod_nonneg fun s _ => by split_ifs <;> norm_num,
    Finset.prod_le_one₀ (fun s _ => by split_ifs <;> norm_num) fun s _ => by split_ifs <;> norm_num⟩

omit [NeZero n] [NeZero q] in
lemma aliveQ_succ (t : ℕ) (ω : ℕ → Config n) :
    aliveQ (q := q) J d (t + 1) ω ≤ aliveQ (q := q) J d t ω := by
  classical
  unfold aliveQ
  rw [Finset.prod_range_succ]
  have h0 : 0 ≤ ∏ s ∈ Finset.range (t + 1), (if GoodQ (q := q) J d s (ω s) then (1 : ℝ) else 0) :=
    Finset.prod_nonneg fun s _ => by split_ifs <;> norm_num
  split_ifs <;> nlinarith

omit [NeZero n] [NeZero q] in
lemma goodQ_of_aliveQ {t : ℕ} {ω : ℕ → Config n} (h : aliveQ (q := q) J d t ω ≠ 0) : GoodQ (q := q) J d t (ω t) := by
  classical
  unfold aliveQ at h
  by_contra hg
  apply h
  exact Finset.prod_eq_zero (Finset.self_mem_range_succ t) (if_neg hg)

omit [NeZero n] [NeZero q] in
lemma aliveQ_eq_one {t : ℕ} {ω : ℕ → Config n} (h : ∀ s ≤ t, GoodQ (q := q) J d s (ω s)) : aliveQ (q := q) J d t ω = 1 := by
  classical
  unfold aliveQ
  exact Finset.prod_eq_one fun s hs => if_pos (h s (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)))

omit [NeZero n] [NeZero q] in
lemma aliveQ_adapted (t : ℕ) : StronglyMeasurable[hist n t] (aliveQ (q := q) (n := n) J d t) := by
  classical
  unfold aliveQ
  exact (Finset.measurable_fun_prod _ fun s hs =>
    TwoChoices.coord_adapted n (fun c : Config n => if GoodQ (q := q) J d s c then (1 : ℝ) else 0)
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))).stronglyMeasurable

/-- **Lemma `lem:witness` (Product bound).** For the 2-Choices chain from `c₀`, a target `J`, a horizon `H`,
a schedule `d` with `d_t ≤ n` and `(J-1)² ≤ n·d_t`, and selected opinions `I` with `k_i ≤ N_i(0)`:
`ℙ(T_J > H and D_t ≤ d_t for all t ≤ H) ≤ ∏_{i∈I} h_0(k_i)`, where `h_0(k)` is the probability that the
scalar chain with kernels `𝒦_t` from `k` avoids `J` within `H` steps. -/
theorem witness_q (c₀ : Config n) (hA : ∀ t, AdmissibleQ n q J (d t)) (I : Finset (Fin n)) (k : Fin n → ℕ)
    (hk : ∀ i ∈ I, k i ≤ size n i c₀) :
    (chain n q c₀).real {ω | ∀ t ≤ H, (∀ i, size n i (ω t) < J) ∧ qcoll n q (ω t) ≤ d t}
      ≤ ∏ i ∈ I, hWQ (n := n) (q := q) J H d 0 (k i) := by
  set μ := chain n q c₀
  -- The killed product.
  set Φ : ℕ → Config n → ℝ := fun t c => ∏ i ∈ I, hWQ (n := n) (q := q) J H d t (size n i c) with hΦ
  have hΦmem : ∀ t c, 0 ≤ Φ t c ∧ Φ t c ≤ 1 := fun t c =>
    ⟨Finset.prod_nonneg fun i _ => (avoidQ_mem hA _ _).1,
      Finset.prod_le_one₀ (fun i _ => (avoidQ_mem hA _ _).1) fun i _ => (avoidQ_mem hA _ _).2⟩
  set Pr : ℕ → (ℕ → Config n) → ℝ := fun t ω => aliveQ (q := q) J d t ω * Φ t (ω t) with hPi
  have hPimeas : ∀ t, StronglyMeasurable (Pr t) := fun t =>
    ((aliveQ_adapted t).mono ((hist n).le t)).mul (TwoChoices.coord_measurable n (Φ t) t).stronglyMeasurable
  have hPiint : ∀ t, Integrable (Pr t) μ := fun t => by
    refine Integrable.of_bound (hPimeas t).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => ?_)
    have h1 := aliveQ_mem (q := q) (J := J) (d := d) t ω
    have h2 := hΦmem t (ω t)
    rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
    nlinarith
  -- One step: `𝔼[Π_{t+1}] ≤ 𝔼[Π_t]` for `t < H`.
  have hstep : ∀ t, t < H → ∫ ω, Pr (t + 1) ω ∂μ ≤ ∫ ω, Pr t ω ∂μ := by
    intro t ht
    set A := aliveQ (q := q) (n := n) J d t
    set Y : (ℕ → Config n) → ℝ := fun ω => Φ (t + 1) (ω (t + 1))
    have hAm : StronglyMeasurable[hist n t] A := aliveQ_adapted t
    have hYint : Integrable Y μ := by
      refine Integrable.of_bound (TwoChoices.coord_measurable n (Φ (t + 1)) (t + 1)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (hΦmem _ _).1]; exact (hΦmem _ _).2
    have hAYint : Integrable (A * Y) μ := by
      refine Integrable.of_bound ((hAm.mono ((hist n).le t)).mul
        (TwoChoices.coord_measurable n (Φ (t + 1)) (t + 1)).stronglyMeasurable).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => ?_)
      have h1 := aliveQ_mem (q := q) (J := J) (d := d) t ω
      have h2 := hΦmem (t + 1) (ω (t + 1))
      simp only [Pi.mul_apply, Y]
      rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
      nlinarith
    -- `Π_{t+1} ≤ A_t·Y`.
    have hle1 : ∫ ω, Pr (t + 1) ω ∂μ ≤ ∫ ω, (A * Y) ω ∂μ := by
      refine integral_mono (hPiint _) hAYint fun ω => ?_
      simp only [hPi, Pi.mul_apply, Y, A]
      exact mul_le_mul_of_nonneg_right (aliveQ_succ t ω) (hΦmem _ _).1
    -- Tower property and the Markov step.
    have htower : ∫ ω, (A * Y) ω ∂μ
        = ∫ ω, A ω * ∫ σ, Φ (t + 1) (update n q (ω t) σ) ∂(sampleLaw n q) ∂μ := by
      rw [← integral_condExp ((hist n).le t)]
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hAm hAYint hYint,
        chain_condExp_next_q n q c₀ (Φ (t + 1)) t] with ω h1 h2
      rw [h1, Pi.mul_apply, h2]
    -- The one-round inequality.
    have hround : ∀ ω, A ω * ∫ σ, Φ (t + 1) (update n q (ω t) σ) ∂(sampleLaw n q) ≤ Pr t ω := by
      intro ω
      by_cases hA0 : A ω = 0
      · simp only [hA0, zero_mul, hPi]
        exact mul_nonneg (aliveQ_mem t ω).1 (hΦmem _ _).1
      · obtain ⟨hlt, hD⟩ := goodQ_of_aliveQ hA0
        refine mul_le_mul_of_nonneg_left ?_ (aliveQ_mem t ω).1
        have hHt : H - t = (H - (t + 1)) + 1 := by omega
        have hdt : H - (H - (t + 1) + 1) = t := by omega
        have hsr := step_prod_le_q (hA t) (ω t) hlt hD I (avoidQ_antitone (H := H) hA (H - (t + 1)))
          (fun j => (avoidQ_mem (H := H) hA _ j).1) (fun j => (avoidQ_mem (H := H) hA _ j).2)
        refine hsr.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
        show _ = avoidQ J H d (H - t) (size n i (ω t))
        rw [hHt]
        simp only [avoidQ, if_pos (hlt i), hdt]
    rw [htower] at hle1
    exact hle1.trans (integral_mono (Integrable.of_bound (by
      exact ((hAm.mono ((hist n).le t)).mul (Measurable.stronglyMeasurable (by
        exact (Measurable.of_discrete (f := fun c : Config n =>
          ∫ σ, Φ (t + 1) (update n q c σ) ∂(sampleLaw n q))).comp
          (measurable_pi_apply (X := fun _ : ℕ => Config n) t)))).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun ω => by
        have h1 := aliveQ_mem (q := q) (J := J) (d := d) t ω
        have h2 : 0 ≤ ∫ σ, Φ (t + 1) (update n q (ω t) σ) ∂(sampleLaw n q) :=
          integral_nonneg fun σ => (hΦmem _ _).1
        have h3 : ∫ σ, Φ (t + 1) (update n q (ω t) σ) ∂(sampleLaw n q) ≤ 1 := by
          calc _ ≤ ∫ _σ, (1 : ℝ) ∂(sampleLaw n q) :=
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
  have hstart : ∫ ω, Pr 0 ω ∂μ ≤ ∏ i ∈ I, hWQ (n := n) (q := q) J H d 0 (k i) := by
    have hb : ∀ᵐ ω ∂μ, Pr 0 ω ≤ ∏ i ∈ I, hWQ (n := n) (q := q) J H d 0 (k i) := by
      filter_upwards [chain_start n q c₀] with ω hω
      simp only [hPi, hΦ, hω]
      calc aliveQ (q := q) J d 0 ω * ∏ i ∈ I, hWQ (n := n) (q := q) J H d 0 (size n i c₀)
          ≤ 1 * ∏ i ∈ I, hWQ (n := n) (q := q) J H d 0 (size n i c₀) :=
            mul_le_mul_of_nonneg_right (aliveQ_mem 0 ω).2 (hΦmem 0 c₀).1
        _ ≤ ∏ i ∈ I, hWQ (n := n) (q := q) J H d 0 (k i) := by
            rw [one_mul]
            exact Finset.prod_le_prod₀ (fun i _ => (avoidQ_mem hA _ _).1)
              fun i hi => avoidQ_antitone hA _ (hk i hi)
    calc ∫ ω, Pr 0 ω ∂μ ≤ ∫ _ω, ∏ i ∈ I, hWQ (n := n) (q := q) J H d 0 (k i) ∂μ :=
          integral_mono_ae (hPiint 0) (integrable_const _) hb
      _ = _ := by simp
  -- The end: the event lies below `Π_H`.
  set E := {ω : ℕ → Config n | ∀ t ≤ H, (∀ i, size n i (ω t) < J) ∧ qcoll n q (ω t) ≤ d t}
  have hEmeas : MeasurableSet E := by
    have : E = ⋂ t ∈ Finset.range (H + 1), (fun ω : ℕ → Config n => ω t) ⁻¹'
        {c | (∀ i, size n i c < J) ∧ qcoll n q c ≤ d t} := by
      ext ω; simp [E]
    rw [this]
    exact Finset.measurableSet_biInter _ fun t _ =>
      measurable_pi_apply t (DiscreteMeasurableSpace.forall_measurableSet _)
  have hend : μ.real E ≤ ∫ ω, Pr H ω ∂μ := by
    rw [← integral_indicator_one hEmeas]
    refine integral_mono ((integrable_const 1).indicator hEmeas) (hPiint H) fun ω => ?_
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      have hal : aliveQ (q := q) J d H ω = 1 := aliveQ_eq_one fun s hs => hω s hs
      have hΦ1 : Φ H (ω H) = 1 := by
        simp only [hΦ]
        refine Finset.prod_eq_one fun i _ => ?_
        show avoidQ J H d (H - H) _ = 1
        rw [Nat.sub_self]
        simp only [avoidQ, if_pos ((hω H le_rfl).1 i)]
      simp only [hPi, hal, hΦ1, mul_one, le_refl]
    · rw [Set.indicator_of_notMem hω]
      exact mul_nonneg (aliveQ_mem H ω).1 (hΦmem _ _).1
  exact hend.trans ((hiter H le_rfl).trans hstart)

/-- **Lemma `lem:witness`, exponential form.** With `p_i = 1 - h_0(k_i)`, the probability is at most
`e^{-∑_i p_i}`. -/
theorem witness_exp_q (c₀ : Config n) (hA : ∀ t, AdmissibleQ n q J (d t)) (I : Finset (Fin n))
    (k : Fin n → ℕ) (hk : ∀ i ∈ I, k i ≤ size n i c₀) :
    (chain n q c₀).real {ω | ∀ t ≤ H, (∀ i, size n i (ω t) < J) ∧ qcoll n q (ω t) ≤ d t}
      ≤ exp (-∑ i ∈ I, (1 - hWQ (n := n) (q := q) J H d 0 (k i))) := by
  refine (witness_q c₀ hA I k hk).trans ?_
  rw [← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => (avoidQ_mem hA _ _).1) fun i _ => ?_
  have := add_one_le_exp (-(1 - hWQ (n := n) (q := q) J H d 0 (k i)))
  linarith

end ReportFacts.QSample

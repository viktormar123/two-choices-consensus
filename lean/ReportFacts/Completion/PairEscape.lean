import ReportFacts.Completion.PairEscapeAux2
import ReportFacts.Completion.PairEscapeAux3

/-!
# L6: escape with constant probability from a small bias (`PairEscape_of_stmt`)

Constants: `W_c = 1.6·10¹⁰`, `C = 1600`, `n₀ = 3`.

Let `A' = pairSet ∩ {b² < 4000x}`, `G_t = {C_s ∈ A' for s ≤ t}` (`peStay`), `f = b²`, and the stopped sum
`L_W = f(C_0) + ∑_{t<W} 1_{G_t}(f(C_{t+1}) - f(C_t))`.

* Lower bound: by the tower property and the drift `𝔼f(c') - f(c) ≥ σ² = 10⁻⁵x²/n` on `pairSet`
  (`pair_drift`), `𝔼L_W ≥ σ²∑_{t<W}ℙ(G_t) ≥ σ²W·ℙ(G_W)`.
* Upper bound: pointwise `L_W ≤ 40000x + 2∑_{t<W}1_{G_t}T(C_t, C_{t+1})` (`path_bound`, `pair_overshoot`),
  with `T = ξ²1{|ξ| ≥ √(4000x)}`, and `𝔼[T(c, c')] ≤ σ²/8` on `pairSet` (`pair_tail`, from I4 and W3).
  So `𝔼L_W ≤ 40000x + Wσ²/4`.
* Since `σ²W ≥ 1.6·10⁵x = 4·40000x`, `ℙ(G_W) ≤ 1/2`.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.CompletionProof

open TwoChoices

/-- The pair set with a small bias. -/
def escSet (n : ℕ) (x : ℝ) (i j : Fin n) : Set (Config n) :=
  {c | c ∈ pairSet n x i j ∧ bias n i j c ^ 2 < 4000 * x}

/-- The tail part `ξ²1{|ξ| ≥ √(4000x)}` of the bias noise, `ξ = b(c') - m(c)`. -/
noncomputable def tailF (n : ℕ) [NeZero n] (x : ℝ) (i j : Fin n) (a b : Config n) : ℝ :=
  {u : ℝ | √(4000 * x) ≤ |u|}.indicator (fun u => u ^ 2) (bias n i j b - wmean n a (pairW i j))

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma ind_mem (S : Set (ℕ → Config n)) (ω : ℕ → Config n) :
    0 ≤ S.indicator (1 : (ℕ → Config n) → ℝ) ω ∧ S.indicator (1 : (ℕ → Config n) → ℝ) ω ≤ 1 := by
  by_cases h : ω ∈ S <;> simp [h]

omit [NeZero n] in
lemma ind_abs (S : Set (ℕ → Config n)) (ω : ℕ → Config n) :
    |S.indicator (1 : (ℕ → Config n) → ℝ) ω| ≤ 1 := by
  by_cases h : ω ∈ S <;> simp [h]

/-- The expectation of the stopped telescoping sum, termwise. -/
lemma lower_step (hF1 : GmeanEq_stmt) (hW1 : WeightedMean_stmt) (hW2 : WeightedVar_stmt)
    (hF2 : PairVar_stmt) {x : ℝ} {i j : Fin n} (hij : i ≠ j) (c : Config n) (t : ℕ) :
    1e-5 * x ^ 2 / n * (chain n c).real (peStay (escSet n x i j) t)
      ≤ ∫ ω, (peStay (escSet n x i j) t).indicator 1 ω *
          (bias n i j (ω (t + 1)) ^ 2 - bias n i j (ω t) ^ 2) ∂(chain n c) := by
  set A := escSet n x i j
  set μ := chain n c
  have hS := peStay_meas A t
  have hSm : MeasurableSet (peStay A t) := (hist n).le t _ hS
  have hAsm : StronglyMeasurable ((peStay A t).indicator (1 : (ℕ → Config n) → ℝ)) :=
    stronglyMeasurable_const.indicator hSm
  have h := pair_tower c hS (fun a b => bias n i j b ^ 2 - bias n i j a ^ 2)
  rw [h]
  have hdr : ∀ a : Config n, ∫ σ, (bias n i j (update n a σ) ^ 2 - bias n i j a ^ 2) ∂(sampleLaw n)
      = ∫ σ, bias n i j (update n a σ) ^ 2 ∂(sampleLaw n) - bias n i j a ^ 2 := fun a => by
    rw [integral_sub (integrable_samples _) (integrable_const _)]; simp
  simp_rw [hdr]
  let g : Config n → ℝ := fun a => ∫ σ, bias n i j (update n a σ) ^ 2 ∂(sampleLaw n) - bias n i j a ^ 2
  calc 1e-5 * x ^ 2 / n * μ.real (peStay A t)
      = ∫ ω, (peStay A t).indicator 1 ω * (fun _ : Config n => 1e-5 * x ^ 2 / n) (ω t) ∂μ := by
        simp only
        rw [integral_mul_const, integral_indicator_one hSm]; ring
    _ ≤ ∫ ω, (peStay A t).indicator 1 ω * g (ω t) ∂μ := by
        refine integral_mono (integrable_mul_coord hAsm (ind_abs _) (fun _ => 1e-5 * x ^ 2 / n) t μ)
          (integrable_mul_coord hAsm (ind_abs _) g t μ) fun ω => ?_
        by_cases hω : ω ∈ peStay A t
        · simp only [indicator_of_mem hω, Pi.one_apply, one_mul]
          exact pair_drift hF1 hW1 hW2 hF2 hij (hω t le_rfl).1
        · simp [indicator_of_notMem hω]

lemma upper_step (hF1 : GmeanEq_stmt) (hW3 : WeightedMgf_stmt) (hF2 : PairVar_stmt)
    (hI4 : TailMoment_stmt) (hn : 3 ≤ n) {x : ℝ} (hxC : 1600 * log n ^ 2 ≤ x) {i j : Fin n} (hij : i ≠ j)
    (c : Config n) (t : ℕ) :
    ∫ ω, (peStay (escSet n x i j) t).indicator 1 ω * tailF n x i j (ω t) (ω (t + 1)) ∂(chain n c)
      ≤ 1.25e-6 * x ^ 2 / n := by
  set A := escSet n x i j
  set μ := chain n c
  have hS := peStay_meas A t
  have hSm : MeasurableSet (peStay A t) := (hist n).le t _ hS
  have hAsm : StronglyMeasurable ((peStay A t).indicator (1 : (ℕ → Config n) → ℝ)) :=
    stronglyMeasurable_const.indicator hSm
  rw [pair_tower c hS (tailF n x i j)]
  have hε : 0 ≤ 1.25e-6 * x ^ 2 / (n : ℝ) := by positivity
  let ε := 1.25e-6 * x ^ 2 / (n : ℝ)
  let g : Config n → ℝ := fun a => ∫ σ, tailF n x i j a (update n a σ) ∂(sampleLaw n)
  calc ∫ ω, (peStay A t).indicator 1 ω * g (ω t) ∂μ
      ≤ ∫ ω, (peStay A t).indicator 1 ω * (fun _ : Config n => ε) (ω t) ∂μ := by
        refine integral_mono (integrable_mul_coord hAsm (ind_abs _) g t μ)
          (integrable_mul_coord hAsm (ind_abs _) (fun _ => ε) t μ) fun ω => ?_
        by_cases hω : ω ∈ peStay A t
        · simp only [indicator_of_mem hω, Pi.one_apply, one_mul]
          exact pair_tail hF1 hW3 hF2 hI4 hij (hω t le_rfl).1 hn hxC
        · simp [indicator_of_notMem hω]
    _ = ε * μ.real (peStay A t) := by
        simp only
        rw [integral_mul_const, integral_indicator_one hSm]; ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left measureReal_le_one hε
    _ = ε := mul_one ε

/-- **L6, the main estimate.** -/
lemma pair_escape_main (hF1 : GmeanEq_stmt) (hW1 : WeightedMean_stmt) (hW2 : WeightedVar_stmt)
    (hW3 : WeightedMgf_stmt) (hF2 : PairVar_stmt) (hI4 : TailMoment_stmt) (hn : 3 ≤ n) {x : ℝ}
    (hxC : 1600 * log n ^ 2 ≤ x) {i j : Fin n} (hij : i ≠ j) {c : Config n} (hc : c ∈ pairSet n x i j) :
    (chain n c).real (peStay (escSet n x i j) ⌈1.6e10 * n / x⌉₊) ≤ 1 / 2 := by
  obtain ⟨hx0, -, -, -⟩ := pair_facts hF1 hij hc
  set μ := chain n c
  set A := escSet n x i j
  set W := ⌈1.6e10 * (n : ℝ) / x⌉₊
  set f : Config n → ℝ := fun a => bias n i j a ^ 2
  set T := tailF n x i j
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases hc0 : bias n i j c ^ 2 < 4000 * x
  swap
  · have hnull : μ (peStay A W) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (chain_start n c))
      show ¬ ω 0 = c
      intro h0
      have h := (hω 0 (Nat.zero_le _)).2
      rw [h0] at h
      exact hc0 h
    simp [measureReal_def, hnull]
  set s2 := 1e-5 * x ^ 2 / n
  have hs2 : 0 < s2 := by positivity
  -- integrability
  have hint_t : ∀ t, Integrable (fun ω => (peStay A t).indicator 1 ω * (f (ω (t + 1)) - f (ω t))) μ :=
    fun t => integrable_ind_pair μ ((hist n).le t _ (peStay_meas A t)) (fun a b => f b - f a) t
  have hintT : ∀ t, Integrable (fun ω => (peStay A t).indicator 1 ω * T (ω t) (ω (t + 1))) μ :=
    fun t => integrable_ind_pair μ ((hist n).le t _ (peStay_meas A t)) T t
  have hint0 : Integrable (fun ω : ℕ → Config n => f (ω 0)) μ := by
    simpa using integrable_mul_coord (A := fun _ => 1) stronglyMeasurable_const (by simp) f 0 μ
  set L : (ℕ → Config n) → ℝ := fun ω =>
    f (ω 0) + ∑ t ∈ Finset.range W, (peStay A t).indicator 1 ω * (f (ω (t + 1)) - f (ω t))
  have hLint : Integrable L μ := hint0.add (integrable_finsetSum _ fun t _ => hint_t t)
  have hL : ∫ ω, L ω ∂μ = ∫ ω, f (ω 0) ∂μ +
      ∑ t ∈ Finset.range W, ∫ ω, (peStay A t).indicator 1 ω * (f (ω (t + 1)) - f (ω t)) ∂μ := by
    simp only [L]
    rw [integral_add hint0 (integrable_finsetSum _ fun t _ => hint_t t),
      integral_finsetSum _ fun t _ => hint_t t]
  -- lower bound
  have hlow : W * s2 * μ.real (peStay A W) ≤ ∫ ω, L ω ∂μ := by
    rw [hL]
    have h0 : 0 ≤ ∫ ω, f (ω 0) ∂μ := integral_nonneg fun ω => sq_nonneg _
    have hsum : ∑ t ∈ Finset.range W, s2 * μ.real (peStay A W)
        ≤ ∑ t ∈ Finset.range W, ∫ ω, (peStay A t).indicator 1 ω * (f (ω (t + 1)) - f (ω t)) ∂μ := by
      refine Finset.sum_le_sum fun t ht => ?_
      refine le_trans ?_ (lower_step hF1 hW1 hW2 hF2 hij c t)
      exact mul_le_mul_of_nonneg_left
        (measureReal_mono (stay_anti A (Finset.mem_range.1 ht).le)) hs2.le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    linarith
  -- upper bound
  have hT0 : ∀ a b, 0 ≤ T a b := fun a b => indicator_nonneg (fun u _ => sq_nonneg u) _
  have hkey : ∀ a ∈ A, ∀ b, f b ≤ 40000 * x + 2 * T a b := fun a ha b =>
    pair_overshoot hF1 hij ha.1 ha.2 b
  have hup : ∫ ω, L ω ∂μ ≤ 40000 * x + 2 * (W * (s2 / 8)) := by
    have hRint : Integrable (fun ω => 40000 * x + 2 * ∑ t ∈ Finset.range W,
        (peStay A t).indicator 1 ω * T (ω t) (ω (t + 1))) μ :=
      (integrable_const (μ := μ) (40000 * x)).add
        ((integrable_finsetSum (Finset.range W) fun t _ => hintT t).const_mul 2)
    refine (integral_mono_ae hLint hRint ?_).trans ?_
    · filter_upwards [chain_start n c] with ω hω0
      refine (path_bound A f T (40000 * x) hT0 hkey ω ?_ W).2
      simp only [f, hω0]; linarith
    · rw [integral_add (integrable_const (μ := μ) (40000 * x))
          ((integrable_finsetSum (Finset.range W) fun t _ => hintT t).const_mul 2),
        integral_const, integral_const_mul, integral_finsetSum _ fun t _ => hintT t]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      have : ∑ t ∈ Finset.range W, ∫ ω, (peStay A t).indicator 1 ω * T (ω t) (ω (t + 1)) ∂μ
          ≤ ∑ t ∈ Finset.range W, s2 / 8 := by
        refine Finset.sum_le_sum fun t _ => ?_
        refine (upper_step hF1 hW3 hF2 hI4 hn hxC hij c t).trans (le_of_eq ?_)
        simp only [s2]; ring
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      linarith
  -- conclusion
  have hW : 1.6e10 * (n : ℝ) / x ≤ W := Nat.le_ceil _
  have hQ : 160000 * x ≤ W * s2 := by
    have : W * s2 ≥ 1.6e10 * (n : ℝ) / x * s2 := mul_le_mul_of_nonneg_right hW hs2.le
    have h2 : 1.6e10 * (n : ℝ) / x * s2 = 160000 * x := by
      simp only [s2]; field_simp; ring
    linarith
  have hQ0 : 0 < W * s2 := by nlinarith
  have hP := hlow.trans hup
  have : W * s2 * μ.real (peStay A W) ≤ W * s2 * (1 / 2) := by nlinarith
  exact le_of_mul_le_mul_left this hQ0

theorem pairEscape_of_proved : PairEscape_of_stmt := by
  intro hF1 hW1 hW2 hW3 hF2 hI4
  refine ⟨1.6e10, by norm_num, 1600, by norm_num, 3, ?_⟩
  intro n hn _ x hxC i j hij c hc
  exact pair_escape_main hF1 hW1 hW2 hW3 hF2 hI4 hn hxC hij hc

end ReportFacts.CompletionProof

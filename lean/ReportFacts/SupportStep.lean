import ReportFacts.GroupNoise
import ReportFacts.Restart

/-!
# The low-`D` drift phase of Lemma `lem:supportincrement`

The report's proof of Lemma `lem:supportincrement` (Growth of the largest group) starts with a phase in which
`D_t` stays below some `d`: there a group of size `j ≥ m̲` gains holders faster than it loses them. The report
couples its increment with `Δ = Bin(n-J, m̲²/n²) - Bin(J, d/n)`. Here we use the moment generating function
of `Δ` instead of the coupling, and an exponential supermartingale instead of Bernstein's maximal inequality.

* `support_mgf_step` (one round): if `m̲ ≤ j = N_i ≤ J ≤ n` and `D ≤ d`, then for `λ ≥ 0`,
  `𝔼 exp(-λ(N_i' - j)) ≤ (1 - p + p·e^{-λ})^{n-J}·(1 - q + q·e^{λ})^J` with `p = (m̲/n)²`, `q = d/n`.
  The right side is `𝔼 exp(-λΔ)`, so this is "the increment dominates `Δ`" in mgf form.
* `support_mgf_step_up` (upper tail): if `j ≤ J ≤ n`, then `𝔼 exp(λ(N_i' - j)) ≤ (1 - r + r·e^{λ})^n`
  with `r = (J/n)²`.
* `exp_gated_maximal` (abstract): an exponential supermartingale that only moves on adapted events `A_t`, on
  which the one-step conditional mgf is at most `e^K`, satisfies the maximal inequality.
* `support_hit` (the phase): from `c₀`, the probability that for all `t ≤ h` both `D_t ≤ d` and `N_i(t) < J`
  is at most `exp(-λ(N_i(0) - m̲ + 1)) + exp(λ(J - 1 - N_i(0)) + h·K)`, whenever `K ≤ 0` and `e^K` bounds the
  one-round mgf of `support_mgf_step`. The first term covers a fall of the group below `m̲`, the second a
  failure to reach `J` in `h` rounds.
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts

section Gated

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m0}

/-- **An exponential supermartingale gated by events (used in Lemma `lem:supportincrement`).** Let `X` be
adapted with increments at most `B`, let `λ ≥ 0`, and let `A_t ∈ 𝓕_t`. Suppose that on `A_t`,
`𝔼[e^{λ(X_{t+1}-X_t)} | 𝓕_t] ≤ e^K`. Put `W_t = ∑_{s<t} 1_{A_s}·(λ(X_{s+1}-X_s) - K)`. Then `e^{W_t}` is a
nonnegative supermartingale with mean `1` at time `0`, so `ε·ℙ(e^{W_t} ≥ ε for some t ≤ H) ≤ 1`. -/
theorem exp_gated_maximal (X : ℕ → Ω → ℝ) (hadapt : ∀ t, StronglyMeasurable[𝒢 t] (X t))
    {B l K : ℝ} (hl : 0 ≤ l) (hB : ∀ t ω, X (t + 1) ω - X t ω ≤ B)
    (A : ℕ → Set Ω) (hA : ∀ t, MeasurableSet[𝒢 t] (A t))
    (hstep : ∀ t, ∀ᵐ ω ∂μ, ω ∈ A t →
      μ[fun ω => exp (l * (X (t + 1) ω - X t ω)) | 𝒢 t] ω ≤ exp K)
    (ε : ℝ) (H : ℕ) :
    ε * μ.real {ω | ∃ t ≤ H, ε ≤ exp (∑ s ∈ Finset.range t,
      (A s).indicator (fun ω => l * (X (s + 1) ω - X s ω) - K) ω)} ≤ 1 := by
  set f : ℕ → Ω → ℝ := fun s => (A s).indicator (fun ω => l * (X (s + 1) ω - X s ω) - K) with hf
  set Z : ℕ → Ω → ℝ := fun t ω => exp (∑ s ∈ Finset.range t, f s ω) with hZ
  set C : ℝ := max (l * B - K) 0 with hC
  have hfle : ∀ s ω, f s ω ≤ C := by
    intro s ω
    by_cases h : ω ∈ A s
    · simp only [hf, Set.indicator_of_mem h]
      have := mul_le_mul_of_nonneg_left (hB s ω) hl
      exact (by linarith : l * (X (s + 1) ω - X s ω) - K ≤ l * B - K).trans (le_max_left _ _)
    · simp only [hf, Set.indicator_of_notMem h]; exact le_max_right _ _
  have hdiff : ∀ s, StronglyMeasurable[𝒢 (s + 1)] fun ω => l * (X (s + 1) ω - X s ω) - K := fun s =>
    (((hadapt (s + 1)).sub ((hadapt s).mono (𝒢.mono (Nat.le_succ s)))).const_mul l).sub
      stronglyMeasurable_const
  have hfmeas : ∀ s t, s + 1 ≤ t → StronglyMeasurable[𝒢 t] (f s) := fun s t hst =>
    ((hdiff s).indicator (𝒢.mono (Nat.le_succ s) _ (hA s))).mono (𝒢.mono hst)
  have hWmeas : ∀ t, StronglyMeasurable[𝒢 t] fun ω => ∑ s ∈ Finset.range t, f s ω := by
    intro t
    have : (fun ω => ∑ s ∈ Finset.range t, f s ω) = ∑ s ∈ Finset.range t, f s := by
      funext ω; simp
    rw [this]
    exact Finset.stronglyMeasurable_sum _ fun s hs => hfmeas s t (Finset.mem_range.1 hs)
  have hZmeas : ∀ t, StronglyMeasurable[𝒢 t] (Z t) := fun t =>
    continuous_exp.comp_stronglyMeasurable (hWmeas t)
  have hZnn : ∀ t ω, 0 ≤ Z t ω := fun t ω => (exp_pos _).le
  have hZint : ∀ t, Integrable (Z t) μ := fun t => by
    refine Integrable.of_bound ((hZmeas t).mono (𝒢.le t)).aestronglyMeasurable (exp (t * C))
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hZnn t ω), exp_le_exp]
    calc ∑ s ∈ Finset.range t, f s ω ≤ ∑ _s ∈ Finset.range t, C := Finset.sum_le_sum fun s _ => hfle s ω
      _ = t * C := by simp
  have hsuper : Supermartingale Z 𝒢 μ := by
    refine supermartingale_nat (fun t => hZmeas t) hZint fun t => ?_
    set Y : Ω → ℝ := fun ω => exp (f t ω)
    have hsplit : Z (t + 1) = Z t * Y := by
      funext ω; simp only [hZ, Y, Pi.mul_apply, ← exp_add, Finset.sum_range_succ]
    have hexpi : Integrable (fun ω => exp (l * (X (t + 1) ω - X t ω))) μ := by
      refine Integrable.of_bound ?_ (exp (l * B)) (Filter.Eventually.of_forall fun ω => ?_)
      · exact (continuous_exp.comp_stronglyMeasurable
          ((((hadapt (t + 1)).mono (𝒢.le _)).sub ((hadapt t).mono (𝒢.le _))).const_mul l)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
        exact mul_le_mul_of_nonneg_left (hB t ω) hl
    have hYsplit : Y = (A t).indicator (fun ω => exp (-K) * exp (l * (X (t + 1) ω - X t ω)))
        + (A t)ᶜ.indicator 1 := by
      funext ω
      simp only [Y, hf, Pi.add_apply]
      by_cases h : ω ∈ A t
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
          Set.indicator_of_notMem (Set.notMem_compl_iff.2 h), add_zero, ← exp_add]
        ring_nf
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h,
          Set.indicator_of_mem (Set.mem_compl h), exp_zero, zero_add, Pi.one_apply]
    have hAm : MeasurableSet[m0] (A t) := 𝒢.le t _ (hA t)
    have hi1 : Integrable ((A t).indicator
        (fun ω => exp (-K) * exp (l * (X (t + 1) ω - X t ω)))) μ := (hexpi.const_mul _).indicator hAm
    have hi2 : Integrable ((A t)ᶜ.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hAm.compl
    have hYint : Integrable Y μ := by rw [hYsplit]; exact hi1.add hi2
    have hc2 : μ[(A t)ᶜ.indicator (1 : Ω → ℝ) | 𝒢 t] = (A t)ᶜ.indicator 1 :=
      condExp_of_stronglyMeasurable (𝒢.le t)
        (stronglyMeasurable_const.indicator (hA t).compl) hi2
    have hZYint : Integrable (Z t * Y) μ := by rw [← hsplit]; exact hZint (t + 1)
    rw [hsplit]
    have hY1 : μ[Y | 𝒢 t] ≤ᵐ[μ] fun _ => 1 := by
      rw [hYsplit]
      filter_upwards [condExp_add hi1 hi2 (𝒢 t), condExp_indicator (hexpi.const_mul (exp (-K))) (hA t),
        condExp_smul (μ := μ) (exp (-K)) (fun ω => exp (l * (X (t + 1) ω - X t ω))) (𝒢 t),
        hstep t] with ω h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, hc2]
      by_cases h : ω ∈ A t
      · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.2 h), add_zero]
        have h3' : μ[fun ω => exp (-K) * exp (l * (X (t + 1) ω - X t ω)) | 𝒢 t] ω
            = exp (-K) * μ[fun ω => exp (l * (X (t + 1) ω - X t ω)) | 𝒢 t] ω := h3
        rw [h3']
        calc exp (-K) * μ[fun ω => exp (l * (X (t + 1) ω - X t ω)) | 𝒢 t] ω
            ≤ exp (-K) * exp K := mul_le_mul_of_nonneg_left (h4 h) (exp_pos _).le
          _ = 1 := by rw [← exp_add]; simp
      · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (Set.mem_compl h), zero_add, Pi.one_apply]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hZmeas t) hZYint hYint, hY1] with ω h1 h2
    rw [h1, Pi.mul_apply]
    calc Z t ω * μ[Y | 𝒢 t] ω ≤ Z t ω * 1 := mul_le_mul_of_nonneg_left h2 (hZnn t ω)
      _ = Z t ω := mul_one _
  have hmax := supermartingale_maximal hsuper hZnn ε H
  have hZ0 : μ[Z 0] = 1 := by simp [hZ]
  rw [hZ0] at hmax
  exact hmax

end Gated

end ReportFacts

namespace ReportFacts.TwoChoices

variable (n : ℕ) [NeZero n]

/-- **One round of the low-`D` drift in Lemma `lem:supportincrement`.** Let group `i` have `j` holders, with
`m̲ ≤ j ≤ J ≤ n`, and let the collision statistic satisfy `D ≤ d`. Then for `λ ≥ 0` the size `N_i'` after one
round satisfies
`𝔼 exp(-λ(N_i' - j)) ≤ (1 - p + p·e^{-λ})^{n-J}·(1 - q + q·e^{λ})^J`, where `p = (m̲/n)²` and `q = d/n`.
The right side is the mgf of `-Δ` for `Δ = Bin(n-J, p) - Bin(J, q)`. The proof: each outsider joins
independently with probability `(j/n)² ≥ p`, each holder leaves with probability `D/n - (j/n)² ≤ q`, and there are
at least `n - J` outsiders and at most `J` holders. -/
theorem support_mgf_step (c : Config n) (i : Fin n) {mlow J : ℕ} {d l : ℝ}
    (hlow : mlow ≤ size n i c) (hJ : size n i c ≤ J) (hJn : J ≤ n) (hD : collision n c ≤ d)
    (hl : 0 ≤ l) :
    ∫ σ, exp (-l * ((size n i (update n c σ) : ℝ) - size n i c)) ∂(sampleLaw n)
      ≤ (1 - ((mlow : ℝ) / n) ^ 2 + ((mlow : ℝ) / n) ^ 2 * exp (-l)) ^ (n - J)
        * (1 - d / n + d / n * exp l) ^ J := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set j := size n i c with hj
  set p : ℝ := ((mlow : ℝ) / n) ^ 2 with hp
  set q : ℝ := d / n with hq
  set A : ℝ := 1 - p + p * exp (-l) with hA
  set B : ℝ := 1 - q + q * exp l with hB
  let ind : Fin n → Fin n × Fin n → ℝ := fun v p => if lab n c v p = i then 1 else 0
  let g : Fin n → Fin n × Fin n → ℝ := fun v p =>
    if c v = i then exp (-l * (ind v p - 1)) else exp (-l * ind v p)
  have hpt : ∀ σ : Samples n,
      exp (-l * ((size n i (update n c σ) : ℝ) - j)) = ∏ v, g v (σ v) := by
    intro σ
    have hjsum : (j : ℝ) = ∑ v, if c v = i then (1 : ℝ) else 0 := size_eq_sum n i c
    have hs : (size n i (update n c σ) : ℝ) = ∑ v, ind v (σ v) := size_eq_sum n i _
    rw [hs, hjsum, ← Finset.sum_sub_distrib, Finset.mul_sum, exp_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : c v = i <;> simp [g, hv]
  have hnn : ∀ v, ∫ p, ind v p ∂(pairLaw n) = lp n c v i := fun v => integral_indicator_lab n c v i
  have hint : ∀ (v : Fin n) (a b : ℝ),
      ∫ p, (if lab n c v p = i then a else b) ∂(pairLaw n) = b + (a - b) * lp n c v i := by
    intro v a b
    have : (fun p => if lab n c v p = i then a else b) = fun p => b + (a - b) * ind v p := by
      funext p; by_cases h : lab n c v p = i <;> simp [ind, h]
    rw [this, integral_add (integrable_const _) (Integrable.of_finite), integral_const_mul, hnn,
      integral_const, probReal_univ, one_smul]
  have hfac : ∀ v, ∫ p, g v p ∂(pairLaw n) ≤ if c v = i then B else A := by
    intro v
    have h0 := lp_nonneg n c v i
    have h1 := lp_le_one n c v i
    by_cases hv : c v = i
    · have hfun : (fun p => g v p) = fun p => if lab n c v p = i then (1 : ℝ) else exp l := by
        funext p; by_cases h : lab n c v p = i <;> simp [g, ind, hv, h]
      rw [hfun, hint]; simp only [hv, ite_true]
      have hin : lp n c v i = 1 - collision n c / n + ((j : ℝ) / n) ^ 2 := lab_prob_in n c v i hv
      have hle : 1 - lp n c v i ≤ q := by
        rw [hin, hq]
        have : collision n c / n ≤ d / n := div_le_div_of_nonneg_right hD hn.le
        nlinarith [sq_nonneg ((j : ℝ) / n)]
      have he : 1 ≤ exp l := one_le_exp hl
      rw [hB]; nlinarith
    · have hfun : (fun p => g v p) = fun p => if lab n c v p = i then exp (-l) else (1 : ℝ) := by
        funext p; by_cases h : lab n c v p = i <;> simp [g, ind, hv, h]
      rw [hfun, hint]; simp only [hv, ite_false]
      have hout : lp n c v i = ((j : ℝ) / n) ^ 2 := lab_prob_out n c v i hv
      have hpj : p ≤ lp n c v i := by
        rw [hout, hp]
        have : (mlow : ℝ) ≤ j := by exact_mod_cast hlow
        have h0' : (0 : ℝ) ≤ mlow := by positivity
        have : (mlow : ℝ) / n ≤ j / n := div_le_div_of_nonneg_right this hn.le
        exact pow_le_pow_left₀ (by positivity) this 2
      have he : exp (-l) ≤ 1 := exp_le_one_iff.2 (by linarith)
      rw [hA]; nlinarith
  have hA0 : 0 ≤ A := by
    have hp1 : p ≤ 1 := by
      rw [hp]
      have : (mlow : ℝ) ≤ n := by exact_mod_cast hlow.trans (hJ.trans hJn)
      have : (mlow : ℝ) / n ≤ 1 := (div_le_one hn).2 this
      nlinarith [div_nonneg (Nat.cast_nonneg mlow) hn.le]
    have : 0 ≤ p := by positivity
    nlinarith [exp_pos (-l)]
  have hA1 : A ≤ 1 := by
    have : 0 ≤ p := by positivity
    have he : exp (-l) ≤ 1 := exp_le_one_iff.2 (by linarith)
    nlinarith
  have hB1 : 1 ≤ B := by
    have hq0 : 0 ≤ q := div_nonneg ((collision_nonneg n c).trans hD) hn.le
    nlinarith [one_le_exp hl]
  calc ∫ σ, exp (-l * ((size n i (update n c σ) : ℝ) - j)) ∂(sampleLaw n)
      = ∫ σ, ∏ v, g v (σ v) ∂(sampleLaw n) := by simp_rw [hpt]
    _ = ∏ v, ∫ p, g v p ∂(pairLaw n) := by rw [sampleLaw, integral_fintype_prod_eq_prod]
    _ ≤ ∏ v, (if c v = i then B else A) := by
        refine Finset.prod_le_prod₀ (fun v _ => ?_) fun v _ => hfac v
        refine integral_nonneg fun p => ?_
        by_cases hv : c v = i <;> simp only [g, hv, ite_true, ite_false] <;> exact (exp_pos _).le
    _ = B ^ j * A ^ (n - j) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        congr 2
        rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        simp [j, size]
    _ ≤ A ^ (n - J) * B ^ J := by
        rw [mul_comm]
        exact mul_le_mul (pow_le_pow_of_le_one hA0 hA1 (by omega)) (pow_le_pow_right₀ hB1 hJ)
          (by positivity) (by positivity)


/-- **The upper tail of one round (Lemma `lem:supportincrement`).** If group `i` has `j ≤ J` holders,
then for `λ ≥ 0`, `𝔼 exp(λ(N_i' - j)) ≤ (1 - r + r·e^{λ})^n` with `r = (J/n)²`: each outsider joins with
probability `(j/n)² ≤ r`, and holders can only leave. -/
theorem support_mgf_step_up (c : Config n) (i : Fin n) {J : ℕ} {l : ℝ}
    (hJ : size n i c ≤ J) (hl : 0 ≤ l) :
    ∫ σ, exp (l * ((size n i (update n c σ) : ℝ) - size n i c)) ∂(sampleLaw n)
      ≤ (1 - ((J : ℝ) / n) ^ 2 + ((J : ℝ) / n) ^ 2 * exp l) ^ n := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set j := size n i c with hj
  set r : ℝ := ((J : ℝ) / n) ^ 2 with hr
  set A : ℝ := 1 - r + r * exp l with hA
  let ind : Fin n → Fin n × Fin n → ℝ := fun v p => if lab n c v p = i then 1 else 0
  let g : Fin n → Fin n × Fin n → ℝ := fun v p =>
    if c v = i then exp (l * (ind v p - 1)) else exp (l * ind v p)
  have hpt : ∀ σ : Samples n,
      exp (l * ((size n i (update n c σ) : ℝ) - j)) = ∏ v, g v (σ v) := by
    intro σ
    have hjsum : (j : ℝ) = ∑ v, if c v = i then (1 : ℝ) else 0 := size_eq_sum n i c
    have hs : (size n i (update n c σ) : ℝ) = ∑ v, ind v (σ v) := size_eq_sum n i _
    rw [hs, hjsum, ← Finset.sum_sub_distrib, Finset.mul_sum, exp_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : c v = i <;> simp [g, hv]
  have hnn : ∀ v, ∫ p, ind v p ∂(pairLaw n) = lp n c v i := fun v => integral_indicator_lab n c v i
  have hint : ∀ (v : Fin n) (a b : ℝ),
      ∫ p, (if lab n c v p = i then a else b) ∂(pairLaw n) = b + (a - b) * lp n c v i := by
    intro v a b
    have : (fun p => if lab n c v p = i then a else b) = fun p => b + (a - b) * ind v p := by
      funext p; by_cases h : lab n c v p = i <;> simp [ind, h]
    rw [this, integral_add (integrable_const _) (Integrable.of_finite), integral_const_mul, hnn,
      integral_const, probReal_univ, one_smul]
  have he : 1 ≤ exp l := one_le_exp hl
  have hr0 : 0 ≤ r := by positivity
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  have hfac : ∀ v, ∫ p, g v p ∂(pairLaw n) ≤ A := by
    intro v
    have h0 := lp_nonneg n c v i
    have h1 := lp_le_one n c v i
    by_cases hv : c v = i
    · have hfun : (fun p => g v p) = fun p => if lab n c v p = i then (1 : ℝ) else exp (-l) := by
        funext p; by_cases h : lab n c v p = i <;> simp [g, ind, hv, h]
      rw [hfun, hint]
      have he' : exp (-l) ≤ 1 := exp_le_one_iff.2 (by linarith)
      nlinarith
    · have hfun : (fun p => g v p) = fun p => if lab n c v p = i then exp l else (1 : ℝ) := by
        funext p; by_cases h : lab n c v p = i <;> simp [g, ind, hv, h]
      rw [hfun, hint]
      have hout : lp n c v i = ((j : ℝ) / n) ^ 2 := lab_prob_out n c v i hv
      have hpj : lp n c v i ≤ r := by
        rw [hout, hr]
        have : (j : ℝ) ≤ J := by exact_mod_cast hJ
        have : (j : ℝ) / n ≤ J / n := div_le_div_of_nonneg_right this hn.le
        exact pow_le_pow_left₀ (by positivity) this 2
      rw [hA]; nlinarith
  calc ∫ σ, exp (l * ((size n i (update n c σ) : ℝ) - j)) ∂(sampleLaw n)
      = ∫ σ, ∏ v, g v (σ v) ∂(sampleLaw n) := by simp_rw [hpt]
    _ = ∏ v, ∫ p, g v p ∂(pairLaw n) := by rw [sampleLaw, integral_fintype_prod_eq_prod]
    _ ≤ ∏ _v : Fin n, A := by
        refine Finset.prod_le_prod₀ (fun v _ => ?_) fun v _ => hfac v
        refine integral_nonneg fun p => ?_
        by_cases hv : c v = i <;> simp only [g, hv, ite_true, ite_false] <;> exact (exp_pos _).le
    _ = A ^ n := by simp

/-- **The low-`D` drift phase of Lemma `lem:supportincrement`, explicit form.** Fix a group `i`, integers
`m̲, J, h` with `J ≤ n`, reals `d`, `λ ≥ 0` and `K ≤ 0` such that `e^K` bounds the one-round mgf of
`support_mgf_step`. From any start `c₀`, the probability that for every `t ≤ h` both `D_t ≤ d` and
`N_i(t) < J` hold, that is, that group `i` has not reached `J` within `h` rounds and the phase has not ended
by `D_t > d`, is at most
`exp(-λ(N_i(0) - m̲ + 1)) + exp(λ(J - 1 - N_i(0)) + h·K)`.
The first term bounds a fall of the group below `m̲`, the second a failure to climb to `J`. The proof stops the
supermartingale `exp(-λ(N_i(t) - N_i(0)) - t·K)` when the path leaves
`{D ≤ d, m̲ ≤ N_i ≤ J}` and applies `exp_gated_maximal`. -/
theorem support_hit (c₀ : Config n) (i : Fin n) {mlow J h : ℕ} {d l K : ℝ} (hl : 0 ≤ l) (hJn : J ≤ n)
    (hK : (1 - ((mlow : ℝ) / n) ^ 2 + ((mlow : ℝ) / n) ^ 2 * exp (-l)) ^ (n - J)
        * (1 - d / n + d / n * exp l) ^ J ≤ exp K) (hK0 : K ≤ 0) :
    (chain n c₀).real {ω | ∀ t ≤ h, collision n (ω t) ≤ d ∧ size n i (ω t) < J}
      ≤ exp (-(l * ((size n i c₀ : ℝ) - mlow + 1)))
        + exp (l * ((J : ℝ) - 1 - size n i c₀) + h * K) := by
  classical
  set μ := chain n c₀
  set N : (ℕ → Config n) → ℕ → ℝ := fun ω t => (size n i (ω t) : ℝ) with hN
  set X : ℕ → (ℕ → Config n) → ℝ := fun t ω => -N ω t with hX
  set G : Set (Config n) := {c | collision n c ≤ d ∧ mlow ≤ size n i c ∧ size n i c ≤ J} with hG
  set A : ℕ → Set (ℕ → Config n) := fun t => {ω | ∀ s ≤ t, ω s ∈ G} with hA
  have hadapt : ∀ t, StronglyMeasurable[hist n t] (X t) := fun t =>
    (coord_adapted n (fun c => -(size n i c : ℝ)) le_rfl).stronglyMeasurable
  have hB : ∀ t ω, X (t + 1) ω - X t ω ≤ n := fun t ω => by
    simp only [hX, hN]
    have h1 : (size n i (ω t) : ℝ) ≤ n := by exact_mod_cast size_le n i (ω t)
    have h2 : (0 : ℝ) ≤ size n i (ω (t + 1)) := Nat.cast_nonneg _
    linarith
  have hAm : ∀ t, MeasurableSet[hist n t] (A t) := fun t => by
    have : A t = ⋂ s, ⋂ (_ : s ≤ t), {ω : ℕ → Config n | ω s ∈ G} := by ext ω; simp [hA]
    rw [this]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun hs => coord_mem_adapted_le n G hs
  have hstep : ∀ t, ∀ᵐ ω ∂μ, ω ∈ A t →
      μ[fun ω => exp (l * (X (t + 1) ω - X t ω)) | hist n t] ω ≤ exp K := by
    intro t
    have hfun : (fun ω : ℕ → Config n => exp (l * (X (t + 1) ω - X t ω)))
        = fun ω => (fun c c' : Config n => exp (-l * ((size n i c' : ℝ) - size n i c))) (ω t) (ω (t + 1)) := by
      funext ω; simp only [hX, hN]; congr 1; ring
    filter_upwards [chain_condExp_pair n c₀
      (fun c c' : Config n => exp (-l * ((size n i c' : ℝ) - size n i c))) t] with ω hω hωA
    rw [hfun, hω]
    obtain ⟨hD, hlow, hJ⟩ := hωA t le_rfl
    exact (support_mgf_step n (ω t) i hlow hJ hJn hD hl).trans hK
  have hgen := exp_gated_maximal (μ := μ) X hadapt hl hB A hAm hstep
  -- Telescoping on the event that the path stays in `G` before `t`.
  have htel : ∀ ω t, (∀ s < t, ω ∈ A s) →
      ∑ s ∈ Finset.range t, (A s).indicator (fun ω => l * (X (s + 1) ω - X s ω) - K) ω
        = l * (N ω 0 - N ω t) - t * K := by
    intro ω t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro hst
      rw [Finset.sum_range_succ, ih fun s hs => hst s (hs.trans (Nat.lt_succ_self t)),
        Set.indicator_of_mem (hst t (Nat.lt_succ_self t))]
      simp only [hX]
      push_cast
      ring
  set N0 : ℝ := (size n i c₀ : ℝ)
  set a1 : ℝ := l * (N0 - mlow + 1)
  set a2 : ℝ := l * (N0 - J + 1) - h * K
  set ε : ℝ := exp (min a1 a2) with hε
  set E := {ω : ℕ → Config n | ∃ t ≤ h, ε ≤ exp (∑ s ∈ Finset.range t,
      (A s).indicator (fun ω => l * (X (s + 1) ω - X s ω) - K) ω)} with hE
  have hincl : {ω : ℕ → Config n | ∀ t ≤ h, collision n (ω t) ≤ d ∧ size n i (ω t) < J}
      ≤ᵐ[μ] E := by
    filter_upwards [chain_start n c₀] with ω hω0
      (hω : ∀ t ≤ h, collision n (ω t) ≤ d ∧ size n i (ω t) < J)
    have hN0 : N ω 0 = N0 := by simp [hN, hω0, N0]
    by_cases hall : ∀ s ≤ h, mlow ≤ size n i (ω s)
    · refine ⟨h, le_rfl, exp_le_exp.2 ((min_le_right _ _).trans (le_of_eq_of_le rfl ?_))⟩
      rw [htel ω h fun s hs r hr => ⟨(hω r (hr.trans hs.le)).1, hall r (hr.trans hs.le),
        (hω r (hr.trans hs.le)).2.le⟩, hN0]
      have : N ω h + 1 ≤ J := by
        simp only [hN]; exact_mod_cast (hω h le_rfl).2
      have := mul_le_mul_of_nonneg_left (by linarith : N0 - J + 1 ≤ N0 - N ω h) hl
      simp only [a2]; linarith
    · push Not at hall
      have hex : ∃ s, s ≤ h ∧ size n i (ω s) < mlow := by
        obtain ⟨s, hs, hs'⟩ := hall; exact ⟨s, hs, hs'⟩
      set ts := Nat.find hex with hts
      obtain ⟨hts_le, hts_lt⟩ := Nat.find_spec hex
      have hbefore : ∀ s < ts, ω ∈ A s := fun s hs r hr => by
        have hrt : r < ts := lt_of_le_of_lt hr hs
        have hmin := Nat.find_min hex hrt
        push Not at hmin
        have hrh : r ≤ h := (hrt.le.trans hts_le)
        exact ⟨(hω r hrh).1, hmin hrh, (hω r hrh).2.le⟩
      refine ⟨ts, hts_le, exp_le_exp.2 ((min_le_left _ _).trans ?_)⟩
      rw [htel ω ts hbefore, hN0]
      have : N ω ts + 1 ≤ mlow := by simp only [hN]; exact_mod_cast hts_lt
      have h1 := mul_le_mul_of_nonneg_left (by linarith : N0 - mlow + 1 ≤ N0 - N ω ts) hl
      have h2 : 0 ≤ -(ts * K) := by
        have : (0 : ℝ) ≤ ts := Nat.cast_nonneg _
        nlinarith
      simp only [a1]; linarith
  have hεpos : 0 < ε := exp_pos _
  have hP : μ.real E ≤ 1 / ε := by
    rw [le_div_iff₀ hεpos, mul_comm]; exact hgen ε h
  calc μ.real {ω | ∀ t ≤ h, collision n (ω t) ≤ d ∧ size n i (ω t) < J}
      ≤ μ.real E := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hincl)
    _ ≤ 1 / ε := hP
    _ = max (exp (-a1)) (exp (-a2)) := by
        rw [hε, one_div, ← exp_neg]
        rcases le_total a1 a2 with h' | h'
        · rw [min_eq_left h', max_eq_left (exp_le_exp.2 (neg_le_neg h'))]
        · rw [min_eq_right h', max_eq_right (exp_le_exp.2 (neg_le_neg h'))]
    _ ≤ exp (-a1) + exp (-a2) := max_le (le_add_of_nonneg_right (exp_pos _).le)
        (le_add_of_nonneg_left (exp_pos _).le)
    _ = _ := by
        rw [show -a2 = l * ((J : ℝ) - 1 - N0) + h * K by simp only [a2]; ring]

end ReportFacts.TwoChoices

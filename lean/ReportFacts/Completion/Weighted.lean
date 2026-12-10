import ReportFacts.Completion.Statements

/-!
# W1–W3: one-round mean, variance and Bernstein bound of a weighted count

`S_w(update c σ) = ∑_v w(lab c v (σ v))`, a sum of independent terms under `sampleLaw = Measure.pi`.
-/

open Real MeasureTheory ProbabilityTheory

namespace ReportFacts.CompletionProof

open TwoChoices

section
variable (n : ℕ) [NeZero n]

/-- The per-agent mean `∑_k p_{v,k} w_k`. -/
noncomputable def wm (c : Config n) (w : Fin n → ℝ) (v : Fin n) : ℝ := ∑ k, lp n c v k * w k

/-- The centered per-agent term. -/
noncomputable def wf (c : Config n) (w : Fin n → ℝ) (v : Fin n) (p : Fin n × Fin n) : ℝ :=
  w (lab n c v p) - wm n c w v

omit [NeZero n] in
lemma wsum_update (c : Config n) (σ : Samples n) (w : Fin n → ℝ) :
    wsum n (update n c σ) w = ∑ v, w (lab n c v (σ v)) := by
  classical
  unfold wsum
  have h : ∀ k, w k * (size n k (update n c σ) : ℝ)
      = ∑ v, if update n c σ v = k then w k else 0 := fun k => by
    rw [size_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  rfl

omit [NeZero n] in
lemma wsum_sub_wmean (c : Config n) (σ : Samples n) (w : Fin n → ℝ) :
    wsum n (update n c σ) w - wmean n c w = ∑ v, wf n c w v (σ v) := by
  rw [wsum_update, wmean, ← Finset.sum_sub_distrib]
  rfl

lemma integral_lab_fun (c : Config n) (v : Fin n) (g : Fin n → ℝ) :
    ∫ p, g (lab n c v p) ∂(pairLaw n) = ∑ k, lp n c v k * g k := by
  classical
  have hpt : ∀ p, g (lab n c v p) = ∑ k, g k * (if lab n c v p = k then (1 : ℝ) else 0) := fun p => by
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ => Integrable.of_finite]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_indicator_lab, mul_comm]

lemma wf_mean (c : Config n) (w : Fin n → ℝ) (v : Fin n) :
    ∫ p, wf n c w v p ∂(pairLaw n) = 0 := by
  unfold wf
  rw [integral_sub Integrable.of_finite (integrable_const _), integral_lab_fun, integral_const,
    probReal_univ, one_smul]
  unfold wm; ring

lemma wf_sq (c : Config n) (w : Fin n → ℝ) (v : Fin n) :
    ∫ p, wf n c w v p ^ 2 ∂(pairLaw n)
      = ∑ k, lp n c v k * w k ^ 2 - (∑ k, lp n c v k * w k) ^ 2 := by
  have hpt : ∀ p, wf n c w v p ^ 2
      = (fun k => w k ^ 2) (lab n c v p) + (-2 * wm n c w v) * w (lab n c v p) + wm n c w v ^ 2 :=
    fun p => by simp only [wf]; ring
  simp_rw [hpt]
  rw [integral_add (Integrable.of_finite) (integrable_const _),
    integral_add (Integrable.of_finite) (Integrable.of_finite), integral_const_mul,
    integral_lab_fun n c v (fun k => w k ^ 2), integral_lab_fun n c v w, integral_const, probReal_univ, one_smul]
  unfold wm; ring

lemma integral_one_agent (v : Fin n) (g : Fin n × Fin n → ℝ) :
    ∫ σ, g (σ v) ∂(sampleLaw n) = ∫ p, g p ∂(pairLaw n) := by
  classical
  set f : Fin n → Fin n × Fin n → ℝ := fun i => if i = v then g else fun _ => 1
  have hpt : ∀ σ : Samples n, g (σ v) = ∏ i, f i (σ i) := by
    intro σ
    rw [Finset.prod_eq_single v (fun c _ hc => by simp [f, hc]) (by simp)]
    simp [f]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), sampleLaw,
    integral_fintype_prod_eq_prod f,
    Finset.prod_eq_single v (fun c _ hc => by simp [f, hc]) (by simp)]
  simp [f]

end

theorem weightedMean_proved : WeightedMean_stmt := by
  intro n _ c w
  have h : ∀ σ : Samples n, wsum n (update n c σ) w = wmean n c w + ∑ v, wf n c w v (σ v) :=
    fun σ => by rw [← wsum_sub_wmean]; ring
  simp_rw [h]
  rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
    one_smul, integral_finsetSum _ fun v _ => Integrable.of_finite]
  simp_rw [integral_one_agent, wf_mean]
  simp

theorem weightedVar_proved : WeightedVar_stmt := by
  intro n _ c w
  simp_rw [wsum_sub_wmean, sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun v _ => Integrable.of_finite]
  unfold wvar
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_finsetSum _ fun u _ => Integrable.of_finite,
    Finset.sum_eq_single v (fun u _ hu => ?_) (by simp)]
  · rw [integral_one_agent n v (fun p => wf n c w v p * wf n c w v p), ← wf_sq]
    simp_rw [sq]
  · rw [integral_two_agents n (Ne.symm hu), wf_mean, zero_mul]

theorem weightedMgf_proved : WeightedMgf_stmt := by
  intro n _ c w B hB l s hl hlB hs
  classical
  have hs1 : |s| = 1 := by
    have : |s| ^ 2 = 1 := by rw [sq_abs, hs]
    nlinarith [abs_nonneg s]
  have hm : ∀ v, |wm n c w v| ≤ B := fun v => by
    unfold wm
    calc |∑ k, lp n c v k * w k| ≤ ∑ k, |lp n c v k * w k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, lp n c v k * B := Finset.sum_le_sum fun k _ => by
          rw [abs_mul, abs_of_nonneg (lp_nonneg n c v k)]
          exact mul_le_mul_of_nonneg_left (hB k) (lp_nonneg n c v k)
      _ = B := by rw [← Finset.sum_mul, lp_sum, one_mul]
  let g : Fin n → Fin n × Fin n → ℝ := fun v p => s * wf n c w v p
  have hbd : ∀ v, ∀ᵐ p ∂(pairLaw n), |g v p| ≤ 2 * B := fun v =>
    Filter.Eventually.of_forall fun p => by
      simp only [g, wf, abs_mul, hs1, one_mul]
      have := hB (lab n c v p)
      have := hm v
      have := abs_sub (w (lab n c v p)) (wm n c w v)
      linarith
  have hmean : ∀ v, ∫ p, g v p ∂(pairLaw n) = 0 := fun v => by
    simp only [g]; rw [integral_const_mul, wf_mean, mul_zero]
  have hsq : ∀ v, ∫ p, g v p ^ 2 ∂(pairLaw n)
      = ∑ k, lp n c v k * w k ^ 2 - (∑ k, lp n c v k * w k) ^ 2 := fun v => by
    simp only [g, mul_pow, hs, one_mul]; exact wf_sq n c w v
  have h := bernstein_mgf_pi (fun _ : Fin n => pairLaw n) g
    (fun v => (Measurable.of_discrete (f := g v)).aestronglyMeasurable) hbd hmean hl hlB
  have hpt : ∀ σ : Samples n, l * (s * (wsum n (update n c σ) w - wmean n c w))
      = l * ∑ v, g v (σ v) := fun σ => by
    rw [wsum_sub_wmean, Finset.mul_sum]
  simp_rw [hpt]
  calc ∫ σ, exp (l * ∑ v, g v (σ v)) ∂(sampleLaw n)
      = ∫ σ, exp (l * ∑ v, g v (σ v)) ∂(Measure.pi fun _ : Fin n => pairLaw n) := rfl
    _ ≤ exp ((∑ v, ∫ p, g v p ^ 2 ∂(pairLaw n)) * bernsteinG (2 * B) l) := h
    _ = exp (wvar n c w * bernsteinG (2 * B) l) := by simp_rw [hsq]; rfl

end ReportFacts.CompletionProof

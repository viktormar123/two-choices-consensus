import ReportFacts.QUpper.GChain
import ReportFacts.Restart

/-!
# Drift to a target set, for a chain driven by any one-round kernel

* `GChain.integral_next`: `𝔼 F(C_{t+1}) = 𝔼 ∫ F dκ(C_t)`.
* `GChain.ae_stay`: a set `S` that the kernel never leaves is never left by the chain.
* `GChain.hit_of_drift`: if `F ≥ 0` drops in mean by `δ` per round on `S ∖ G`, and does not rise on
  `S ∩ G`, then `δ(H+1)·ℙ(C_k ∉ G for all k ≤ H) ≤ F(c₀)`. This is the stopping argument of monograph
  Lemma `ne:entropy` ("Sum the expected decrease through the first `t` rounds").
-/

open MeasureTheory ProbabilityTheory Finset

namespace ReportFacts.GChain

open TwoChoices (Config hist)

variable {n : ℕ} (κ : Kernel (Config n) (Config n)) [IsMarkovKernel κ]

lemma int_coord (c₀ : Config n) (F : Config n → ℝ) (t : ℕ) :
    Integrable (fun ω : ℕ → Config n => F (ω t)) (chain κ c₀) :=
  TwoChoices.integrable_of_bdd (TwoChoices.coord_measurable n F t).stronglyMeasurable
    (fun ω => TwoChoices.abs_le_sum_abs F (ω t)) _

/-- `𝔼 F(C_{t+1}) = 𝔼 ∫ F dκ(C_t)`. -/
lemma integral_next (c₀ : Config n) (F : Config n → ℝ) (t : ℕ) :
    ∫ ω, F (ω (t + 1)) ∂(chain κ c₀) = ∫ ω, (∫ z, F z ∂(κ (ω t))) ∂(chain κ c₀) := by
  rw [← integral_condExp ((hist n).le t)]
  exact integral_congr_ae (condExp_next κ c₀ F t)

lemma integral_start (c₀ : Config n) (F : Config n → ℝ) :
    ∫ ω, F (ω 0) ∂(chain κ c₀) = F c₀ := by
  rw [integral_congr_ae (g := fun _ => F c₀) (by
    filter_upwards [chain_start κ c₀] with ω hω; rw [hω])]
  simp

/-- A set that the kernel never leaves is almost surely never left. -/
lemma ae_stay {S : Set (Config n)} (hS : ∀ c ∈ S, κ c Sᶜ = 0) {c₀ : Config n} (h₀ : c₀ ∈ S) (t : ℕ) :
    ∀ᵐ ω ∂(chain κ c₀), ω t ∈ S := by
  classical
  induction t with
  | zero =>
    filter_upwards [chain_start κ c₀] with ω hω
    rw [hω]; exact h₀
  | succ t ih =>
    set g : Config n → ℝ := fun c => if c ∈ S then 0 else 1 with hg
    have hgi : g = Sᶜ.indicator 1 := by
      ext z
      by_cases h : z ∈ S <;> simp [hg, h]
    have h1 : ∫ ω, g (ω (t + 1)) ∂(chain κ c₀) = 0 := by
      rw [integral_next]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ih] with ω hω
      rw [hgi, integral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _), measureReal_def,
        hS _ hω, ENNReal.toReal_zero]
      rfl
    have hnn : 0 ≤ᵐ[chain κ c₀] fun ω => g (ω (t + 1)) :=
      Filter.Eventually.of_forall fun ω => by
        simp only [hg, Pi.zero_apply]
        split_ifs <;> norm_num
    have h2 := (integral_eq_zero_iff_of_nonneg_ae hnn (int_coord κ c₀ g (t + 1))).1 h1
    filter_upwards [h2] with ω hω
    by_contra h
    simp [hg, h] at hω

open Classical in
/-- **Drift to a target.** If `F ≥ 0`, the kernel never leaves `S`, and on `S` the mean of `F` after one
round plus `δ·1[c ∉ G]` is at most `F(c)`, then `δ(H+1)·ℙ(C_k ∉ G for all k ≤ H) ≤ F(c₀)`. -/
theorem hit_of_drift {F : Config n → ℝ} (hF0 : ∀ c, 0 ≤ F c) {S G : Set (Config n)}
    (hS : ∀ c ∈ S, κ c Sᶜ = 0) {δ : ℝ}
    (hdrift : ∀ c ∈ S, (∫ z, F z ∂(κ c)) + δ * (if c ∈ G then 0 else 1) ≤ F c)
    {c₀ : Config n} (h₀ : c₀ ∈ S) (H : ℕ) :
    δ * (H + 1) * (chain κ c₀).real {ω | ∀ k ≤ H, ω k ∉ G} ≤ F c₀ := by
  classical
  set μ := chain κ c₀
  set g : Config n → ℝ := fun c => if c ∈ G then 0 else 1 with hg
  have step : ∀ t, ∫ ω, F (ω (t + 1)) ∂μ + δ * ∫ ω, g (ω t) ∂μ ≤ ∫ ω, F (ω t) ∂μ := by
    intro t
    rw [integral_next, ← integral_const_mul, ← integral_add]
    · refine integral_mono_ae ?_ (int_coord κ c₀ F t) ?_
      · exact (int_coord κ c₀ (fun c => ∫ z, F z ∂(κ c)) t).add
          ((int_coord κ c₀ g t).const_mul δ)
      · filter_upwards [ae_stay κ hS h₀ t] with ω hω
        exact hdrift _ hω
    · exact int_coord κ c₀ (fun c => ∫ z, F z ∂(κ c)) t
    · exact (int_coord κ c₀ g t).const_mul δ
  have tele : ∀ H : ℕ, ∫ ω, F (ω (H + 1)) ∂μ + δ * ∑ t ∈ range (H + 1), ∫ ω, g (ω t) ∂μ ≤ F c₀ := by
    intro H
    induction H with
    | zero =>
      have := step 0
      rw [integral_start κ c₀ F] at this
      simpa using this
    | succ H ih =>
      rw [sum_range_succ, mul_add]
      have := step (H + 1)
      linarith
  have hA : ∀ t ≤ H, μ.real {ω | ∀ k ≤ H, ω k ∉ G} ≤ ∫ ω, g (ω t) ∂μ := by
    intro t ht
    rw [← integral_indicator_one (TwoChoices.measurableSet_avoid n G H)]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator (TwoChoices.measurableSet_avoid n G H))
      (int_coord κ c₀ g t) fun ω => ?_
    by_cases h : ω ∈ {ω : ℕ → Config n | ∀ k ≤ H, ω k ∉ G}
    · rw [Set.indicator_of_mem h]
      simp [hg, h t ht]
    · rw [Set.indicator_of_notMem h]
      simp only [hg]
      split_ifs <;> norm_num
  have hFnn : 0 ≤ ∫ ω, F (ω (H + 1)) ∂μ := integral_nonneg fun ω => hF0 _
  have hsum : ((H : ℝ) + 1) * μ.real {ω | ∀ k ≤ H, ω k ∉ G} ≤ ∑ t ∈ range (H + 1), ∫ ω, g (ω t) ∂μ := by
    calc ((H : ℝ) + 1) * μ.real {ω | ∀ k ≤ H, ω k ∉ G}
        = ∑ t ∈ range (H + 1), μ.real {ω | ∀ k ≤ H, ω k ∉ G} := by simp
      _ ≤ _ := sum_le_sum fun t ht => hA t (Nat.lt_succ_iff.1 (mem_range.1 ht))
  have := tele H
  by_cases hδ : 0 ≤ δ
  · nlinarith [mul_le_mul_of_nonneg_left hsum hδ]
  · have h0 : 0 ≤ μ.real {ω | ∀ k ≤ H, ω k ∉ G} := measureReal_nonneg
    have : δ * (H + 1) * μ.real {ω | ∀ k ≤ H, ω k ∉ G} ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) h0
    linarith [hF0 c₀]

end ReportFacts.GChain

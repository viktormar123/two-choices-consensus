import ReportFacts.QUpper.Drift
import ReportFacts.Supermartingale

/-!
# Supermartingales killed on leaving a set, for a chain driven by any one-round kernel

Every stopping argument of the monograph's completion section (`fin:gate`, `fin:normfinisher`) has the same
form: a nonnegative function `F t c` of time and state whose one-round mean does not rise while the state is
in a region `R`, evaluated up to and including the first row outside `R` ("including the full entering
row"). With `live R t ω = 1[ω s ∈ R for all s < t]`, the process `live R t ω · F t (ω t)` is a nonnegative
supermartingale (`killed_supermartingale`). Hence

* `killed_crossing`: `ℙ(∃ t ≤ H, ω s ∈ R for s < t, and F t (ω t) ≥ ε) ≤ F 0 c₀ / ε`;
* `killed_expect`: `𝔼[live R t · F t (ω t)] ≤ F 0 c₀`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace ReportFacts.GChain

open TwoChoices (Config hist)

variable {n : ℕ} (κ : Kernel (Config n) (Config n)) [IsMarkovKernel κ]

open Classical in
/-- `live R t ω = 1` if `ω s ∈ R` for every `s < t`, and `0` otherwise. -/
noncomputable def live (R : Set (Config n)) (t : ℕ) (ω : ℕ → Config n) : ℝ :=
  ∏ s ∈ range t, if ω s ∈ R then 1 else 0

lemma live_mem (R : Set (Config n)) (t : ℕ) (ω : ℕ → Config n) : 0 ≤ live R t ω ∧ live R t ω ≤ 1 := by
  classical
  unfold live
  exact ⟨prod_nonneg fun s _ => by split_ifs <;> norm_num,
    prod_le_one₀ (fun s _ => by split_ifs <;> norm_num) fun s _ => by split_ifs <;> norm_num⟩

open Classical in
lemma live_succ (R : Set (Config n)) (t : ℕ) (ω : ℕ → Config n) :
    live R (t + 1) ω = live R t ω * (if ω t ∈ R then 1 else 0) := by
  classical
  unfold live
  rw [prod_range_succ]

lemma live_eq_one {R : Set (Config n)} {t : ℕ} {ω : ℕ → Config n} (h : ∀ s < t, ω s ∈ R) :
    live R t ω = 1 := by
  classical
  unfold live
  exact prod_eq_one fun s hs => if_pos (h s (mem_range.1 hs))

lemma live_adapted (R : Set (Config n)) {t u : ℕ} (htu : t ≤ u + 1) :
    StronglyMeasurable[hist n u] (live R t) := by
  classical
  unfold live
  exact (Finset.measurable_fun_prod _ fun s hs =>
    TwoChoices.coord_adapted n (fun c : Config n => if c ∈ R then (1 : ℝ) else 0)
      (by have := mem_range.1 hs; omega)).stronglyMeasurable

/-- `live R t · F t (ω t)`. -/
noncomputable def killed (R : Set (Config n)) (F : ℕ → Config n → ℝ) (t : ℕ) (ω : ℕ → Config n) : ℝ :=
  live R t ω * F t (ω t)

lemma killed_integrable (R : Set (Config n)) (F : ℕ → Config n → ℝ) (c₀ : Config n) (t : ℕ) :
    Integrable (killed R F t) (chain κ c₀) := by
  refine TwoChoices.integrable_of_bdd (C := ∑ z, |F t z|)
    (((live_adapted R (Nat.le_succ t) (u := t)).mono ((hist n).le t)).mul
      (TwoChoices.coord_measurable n (F t) t).stronglyMeasurable) (fun ω => ?_) _
  have h1 := live_mem R t ω
  have h2 := TwoChoices.abs_le_sum_abs (F t) (ω t)
  simp only [Pi.mul_apply]
  rw [abs_mul, abs_of_nonneg h1.1]
  nlinarith [abs_nonneg (F t (ω t))]

/-- **The killed process is a supermartingale.** -/
theorem killed_supermartingale {R : Set (Config n)} {F : ℕ → Config n → ℝ} (hF0 : ∀ t c, 0 ≤ F t c)
    (hF : ∀ t, ∀ c ∈ R, ∫ z, F (t + 1) z ∂(κ c) ≤ F t c) (c₀ : Config n) :
    Supermartingale (killed R F) (hist n) (chain κ c₀) := by
  classical
  refine supermartingale_nat (fun t => ?_) (fun t => killed_integrable κ R F c₀ t) fun t => ?_
  · exact (live_adapted R (Nat.le_succ t)).mul
      (TwoChoices.coord_adapted n (F t) le_rfl).stronglyMeasurable
  · set μ := chain κ c₀
    have hAm : StronglyMeasurable[hist n t] (live R (t + 1)) := live_adapted R le_rfl
    have hYint : Integrable (fun ω : ℕ → Config n => F (t + 1) (ω (t + 1))) μ := int_coord κ c₀ _ _
    have hAYint : Integrable (killed R F (t + 1)) μ := killed_integrable κ R F c₀ (t + 1)
    have hkill : killed R F (t + 1) = live R (t + 1) * fun ω => F (t + 1) (ω (t + 1)) := rfl
    rw [hkill] at hAYint ⊢
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hAm hAYint hYint,
      condExp_next κ c₀ (F (t + 1)) t] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, live_succ]
    unfold killed
    by_cases hR : ω t ∈ R
    · rw [if_pos hR, mul_one]
      exact mul_le_mul_of_nonneg_left (hF t _ hR) (live_mem R t ω).1
    · rw [if_neg hR, mul_zero, zero_mul]
      exact mul_nonneg (live_mem R t ω).1 (hF0 t _)

/-- **Killed crossing bound.** `ℙ(∃ t ≤ H with ω s ∈ R for all s < t and F t (ω t) ≥ ε) ≤ F 0 c₀ / ε`. -/
theorem killed_crossing {R : Set (Config n)} {F : ℕ → Config n → ℝ} (hF0 : ∀ t c, 0 ≤ F t c)
    (hF : ∀ t, ∀ c ∈ R, ∫ z, F (t + 1) z ∂(κ c) ≤ F t c) (c₀ : Config n) {ε : ℝ} (hε : 0 < ε) (H : ℕ) :
    (chain κ c₀).real {ω | ∃ t ≤ H, (∀ s < t, ω s ∈ R) ∧ ε ≤ F t (ω t)} ≤ F 0 c₀ / ε := by
  have h := ReportFacts.supermartingale_maximal (killed_supermartingale κ hF0 hF c₀)
    (fun t ω => mul_nonneg (live_mem R t ω).1 (hF0 t _)) ε H
  have h0 : (chain κ c₀)[killed R F 0] = F 0 c₀ := by
    have : killed R F 0 = fun ω => F 0 (ω 0) := by
      funext ω; unfold killed live; simp
    rw [this, integral_start]
  rw [h0] at h
  rw [le_div_iff₀ hε, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_) hε.le) h
  obtain ⟨t, ht, hR, hεt⟩ := hω
  refine ⟨t, ht, ?_⟩
  unfold killed
  rw [live_eq_one hR, one_mul]
  exact hεt

/-- **Killed mean bound.** `𝔼[live R t · F t (ω t)] ≤ F 0 c₀`. -/
theorem killed_expect {R : Set (Config n)} {F : ℕ → Config n → ℝ} (hF0 : ∀ t c, 0 ≤ F t c)
    (hF : ∀ t, ∀ c ∈ R, ∫ z, F (t + 1) z ∂(κ c) ≤ F t c) (c₀ : Config n) (t : ℕ) :
    ∫ ω, live R t ω * F t (ω t) ∂(chain κ c₀) ≤ F 0 c₀ := by
  have hX := killed_supermartingale κ hF0 hF c₀
  have h1 : ∫ ω, killed R F t ω ∂(chain κ c₀) ≤ ∫ ω, killed R F 0 ω ∂(chain κ c₀) := by
    rw [← integral_condExp ((hist n).le 0)]
    exact integral_mono_ae integrable_condExp (killed_integrable κ R F c₀ 0) (hX.condExp_ae_le (Nat.zero_le t))
  have h0 : killed R F 0 = fun ω => F 0 (ω 0) := by
    funext ω; unfold killed live; simp
  rw [h0, integral_start] at h1
  exact h1

end ReportFacts.GChain

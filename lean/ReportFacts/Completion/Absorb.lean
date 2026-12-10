import ReportFacts.Completion.Statements

/-!
# I3c: an extinct opinion stays extinct

One round cannot create holders of an opinion that nobody holds (`size_update_le`, `newcomers_of_size_zero`).
By the conditional one-round law (`chain_condExp_next`), almost surely `N_k(t) = 0` implies `N_k(t+1) = 0`
for every `t`; a countable intersection and an induction give the statement.
-/

open MeasureTheory ProbabilityTheory

namespace ReportFacts.CompletionProof

open TwoChoices

lemma absorb_update (n : ℕ) (k : Fin n) (c : Config n) (σ : Samples n) (h : size n k c = 0) :
    size n k (update n c σ) = 0 := by
  have := size_update_le n k c σ
  rw [h, newcomers_of_size_zero n k c σ h] at this
  omega

lemma absorb_step (n : ℕ) [NeZero n] (c₀ : Config n) (k : Fin n) (t : ℕ) :
    ∀ᵐ ω ∂(chain n c₀), size n k (ω t) = 0 → size n k (ω (t + 1)) = 0 := by
  set μ := chain n c₀
  let F : Config n → ℝ := fun z => if size n k z = 0 then 0 else 1
  have hF0 : ∀ z, 0 ≤ F z := fun z => by simp only [F]; split_ifs <;> norm_num
  let A : Set (ℕ → Config n) := {ω | ω t ∈ {z | size n k z = 0}}
  have hA : MeasurableSet[hist n t] A := coord_mem_adapted n _ t
  have hA' : MeasurableSet A := (hist n).le t _ hA
  have hint : Integrable (fun ω : ℕ → Config n => F (ω (t + 1))) μ := by
    refine Integrable.of_bound (C := 1) (coord_measurable n F (t + 1)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only [F]; split_ifs <;> norm_num
  have h0 : ∫ ω in A, F (ω (t + 1)) ∂μ = 0 := by
    rw [← setIntegral_condExp ((hist n).le t) hint hA]
    have hce := chain_condExp_next n c₀ F t
    rw [setIntegral_congr_ae hA' (hce.mono fun ω hω _ => hω)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω => ?_
    have hω' : size n k (ω t) = 0 := hω
    simp [F, absorb_update n k (ω t) _ hω']
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω => hF0 _) hint.integrableOn).1 h0
  rw [Filter.EventuallyEq, ae_restrict_iff' hA'] at hae
  filter_upwards [hae] with ω hω h
  have := hω h
  simp only [F, Pi.zero_apply] at this
  by_contra hne
  simp [hne] at this

theorem absorb_proved : Absorb_stmt := by
  intro n _ c₀ k
  have h := ae_all_iff.2 fun t => absorb_step n c₀ k t
  filter_upwards [h] with ω hω
  intro t s hts h0
  induction s, hts using Nat.le_induction with
  | base => exact h0
  | succ s _ ih => exact hω s ih

end ReportFacts.CompletionProof

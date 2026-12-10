import Mathlib

/-!
# A variance bound for functions of independent coordinates (Efron–Stein form)

For independent coordinates `y_v ~ ρ`, any function `F` and any fixed values `a_v`,

`Var(F) ≤ ∑_v 𝔼[(F(y) - F(y with y_v := a_v))²]`.

The proof of Lemma `lem:energy` reveals the updaters one at a time and bounds each martingale difference by the
effect of changing one updater's output. This lemma is that argument: induction on the number of coordinates, with
the law of total variance at each step.
-/

open MeasureTheory ProbabilityTheory

namespace ReportFacts

variable {X : Type*} [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]

/-- `∫(h-b)² = ∫(h-∫h)² + (∫h-b)²` for a probability measure on a finite space. -/
lemma integral_sq_sub_eq (ν : Measure X) [IsProbabilityMeasure ν] (h : X → ℝ) (b : ℝ) :
    ∫ x, (h x - b) ^ 2 ∂ν = ∫ x, (h x - ∫ z, h z ∂ν) ^ 2 ∂ν + (∫ z, h z ∂ν - b) ^ 2 := by
  have hexp : ∀ c : ℝ, ∫ x, (h x - c) ^ 2 ∂ν = ∫ x, h x ^ 2 ∂ν - 2 * c * ∫ x, h x ∂ν + c ^ 2 := by
    intro c
    have : ∀ x, (h x - c) ^ 2 = h x ^ 2 - 2 * c * h x + c ^ 2 := fun x => by ring
    simp_rw [this]
    rw [integral_add Integrable.of_finite (integrable_const _),
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const,
      probReal_univ, one_smul]
  rw [hexp, hexp]
  ring

lemma integral_sq_sub_le (ν : Measure X) [IsProbabilityMeasure ν] (h : X → ℝ) (b : ℝ) :
    ∫ x, (h x - ∫ z, h z ∂ν) ^ 2 ∂ν ≤ ∫ x, (h x - b) ^ 2 ∂ν := by
  rw [integral_sq_sub_eq ν h b]; nlinarith [sq_nonneg (∫ z, h z ∂ν - b)]

/-- Jensen: `(∫h)² ≤ ∫h²`. -/
lemma sq_integral_le (ν : Measure X) [IsProbabilityMeasure ν] (h : X → ℝ) :
    (∫ x, h x ∂ν) ^ 2 ≤ ∫ x, h x ^ 2 ∂ν := by
  have := integral_sq_sub_eq ν h 0
  simp only [sub_zero] at this
  rw [this]
  nlinarith [integral_nonneg (μ := ν) fun x => sq_nonneg (h x - ∫ z, h z ∂ν)]

variable {Y : Type*} [MeasurableSpace Y] [Finite Y] [MeasurableSingletonClass Y]

/-- Integrate over agent `0` first, inside. -/
lemma integral_pi_cons (ρ : Measure Y) [IsProbabilityMeasure ρ] {m : ℕ}
    (H : (Fin (m + 1) → Y) → ℝ) :
    ∫ y, H y ∂(Measure.pi fun _ => ρ)
      = ∫ τ, ∫ s, H (Fin.cons s τ) ∂ρ ∂(Measure.pi fun _ : Fin m => ρ) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ρ) 0
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Y) 0
  have he : ∀ y0 (y : Fin m → Y), e.symm (y0, y) = Fin.cons y0 y := by
    intro y0 y; ext v
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']
  have h1 : ∫ y, H y ∂(Measure.pi fun _ => ρ)
      = ∫ y, (fun p => H (e.symm p)) (e y) ∂(Measure.pi fun _ => ρ) := by
    simp only [MeasurableEquiv.symm_apply_apply]
  have h2 := hmp.integral_comp' (fun p : Y × (Fin m → Y) => H (e.symm p))
  have h3 : ∫ p, (fun p : Y × (Fin m → Y) => H (e.symm p)) p ∂(ρ.prod (Measure.pi fun _ : Fin m => ρ))
      = ∫ s, ∫ τ, H (e.symm (s, τ)) ∂(Measure.pi fun _ : Fin m => ρ) ∂ρ :=
    integral_prod _ Integrable.of_finite
  rw [h1, h2, h3, integral_integral_swap Integrable.of_finite]
  simp only [he]

/-- **Efron–Stein.** For independent coordinates `y_v ~ ρ`, any `F` and fixed values `a_v`:
`∫(F - ∫F)² ≤ ∑_v ∫(F(y) - F(y with y_v := a_v))²`. -/
theorem efron_stein (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    ∀ (m : ℕ) (F : (Fin m → Y) → ℝ) (a : Fin m → Y),
      ∫ y, (F y - ∫ z, F z ∂(Measure.pi fun _ => ρ)) ^ 2 ∂(Measure.pi fun _ => ρ)
        ≤ ∑ v, ∫ y, (F y - F (Function.update y v (a v))) ^ 2 ∂(Measure.pi fun _ => ρ) := by
  intro m
  induction m with
  | zero =>
    intro F a
    have hc : ∀ y : Fin 0 → Y, F y = F Fin.elim0 := fun y => congrArg F (Subsingleton.elim _ _)
    simp only [hc, integral_const, probReal_univ, one_smul, sub_self]
    simp
  | succ m ih =>
    intro F a
    set π' := Measure.pi fun _ : Fin m => ρ
    set G : (Fin m → Y) → ℝ := fun τ => ∫ s, F (Fin.cons s τ) ∂ρ
    have hc : ∫ z, F z ∂(Measure.pi fun _ => ρ) = ∫ τ, G τ ∂π' := integral_pi_cons ρ F
    rw [hc, integral_pi_cons ρ, Fin.sum_univ_succ, integral_pi_cons ρ]
    -- The law of total variance in agent `0`.
    have hsplit : ∀ τ, ∫ s, (F (Fin.cons s τ) - ∫ τ, G τ ∂π') ^ 2 ∂ρ
        = ∫ s, (F (Fin.cons s τ) - G τ) ^ 2 ∂ρ + (G τ - ∫ τ, G τ ∂π') ^ 2 :=
      fun τ => integral_sq_sub_eq ρ _ _
    simp only [hsplit]
    rw [integral_add Integrable.of_finite Integrable.of_finite]
    refine add_le_add ?_ ?_
    · -- Agent `0`: the mean over `s` is the best constant.
      refine integral_mono Integrable.of_finite Integrable.of_finite fun τ => ?_
      simp only [Fin.update_cons_zero]
      exact integral_sq_sub_le ρ _ _
    · -- The other agents: induction and Jensen.
      refine (ih G (fun v => a v.succ)).trans ?_
      refine Finset.sum_le_sum fun v _ => ?_
      rw [integral_pi_cons ρ]
      refine integral_mono Integrable.of_finite Integrable.of_finite fun τ => ?_
      simp only [← Fin.cons_update]
      have : G τ - G (Function.update τ v (a v.succ))
          = ∫ s, (F (Fin.cons s τ) - F (Fin.cons s (Function.update τ v (a v.succ)))) ∂ρ :=
        (integral_sub Integrable.of_finite Integrable.of_finite).symm
      rw [this]
      exact sq_integral_le ρ _

end ReportFacts

import Mathlib

/-!
# A Jensen gap for sums of independent Bernoulli variables

Monograph Lemma `ne:entropy`, paragraph "A finite Jensen-gap estimate". With `g(z) = z log z`,
`Z = ∑ B_i` independent Bernoulli with means `p_i`, mean `μ` and variance `V = ∑ p_i(1-p_i)`,
`𝔼 g(a + Z) ≥ g(a + μ) + V/(2(a + μ + 1))` for every `a ≥ 0`.

The monograph reveals the variables one at a time inside a martingale. Here the law of `Z` is the
explicit sum over subsets `T` with weight `∏_{T} p ∏_{s∖T} (1-p)`, and the bound is an induction on `s`:
one new variable costs the strong convexity of `g` on `[b, b+1]` (`mul_log_strong`) and the convexity of
`1/x` (`inv_mix`).

* `pbw s p T`: the weight of `T ⊆ s`.
* `pb_gap`: the Jensen gap above, for the subset sum.
* `integral_pi_count`: under a product of probability measures, the law of `#{i | σ i ∈ E i}` is that
  subset sum, with `p_i = μ(E i)`.
-/

open Real Finset MeasureTheory

namespace ReportFacts.QUpper

/-- **Strong convexity of `z log z` on `[b, b+1]`.** -/
lemma mul_log_strong {b p : ℝ} (hb : 0 ≤ b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (b + p) * log (b + p) + p * (1 - p) / (2 * (b + 1))
      ≤ p * ((b + 1) * log (b + 1)) + (1 - p) * (b * log b) := by
  have hb1 : 0 < b + 1 := by linarith
  set h : ℝ → ℝ := fun z => z * log z - z ^ 2 / (2 * (b + 1)) with hh
  have hconv : ConvexOn ℝ (Set.Icc b (b + 1)) h := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (f' := fun z => log z + 1 - z / (b + 1)) (f'' := fun z => z⁻¹ - 1 / (b + 1)) ?_ ?_ ?_ ?_
    · exact (continuous_mul_log.sub (by fun_prop)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : x ≠ 0 := (lt_of_le_of_lt hb hx.1).ne'
      have := (hasDerivAt_mul_log hx0).sub ((hasDerivAt_pow 2 x).div_const (2 * (b + 1)))
      convert this.hasDerivWithinAt using 1
      field_simp
      ring
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : x ≠ 0 := (lt_of_le_of_lt hb hx.1).ne'
      have := ((hasDerivAt_log hx0).add_const 1).sub ((hasDerivAt_id' x).div_const (b + 1))
      convert this.hasDerivWithinAt using 1
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_of_le_of_lt hb hx.1
      rw [sub_nonneg, one_div]
      exact inv_anti₀ hx0 hx.2.le
  have key := hconv.2 (show b ∈ Set.Icc b (b + 1) from ⟨le_rfl, by linarith⟩)
    (show b + 1 ∈ Set.Icc b (b + 1) from ⟨by linarith, le_rfl⟩)
    (show (0 : ℝ) ≤ 1 - p by linarith) hp0 (by ring)
  simp only [hh, smul_eq_mul] at key
  have e : (1 - p) * b + p * (b + 1) = b + p := by ring
  rw [e] at key
  have hq : (1 - p) * (b ^ 2 / (2 * (b + 1))) + p * ((b + 1) ^ 2 / (2 * (b + 1)))
      - (b + p) ^ 2 / (2 * (b + 1)) = p * (1 - p) / (2 * (b + 1)) := by
    field_simp
    ring
  linarith

/-- Convexity of `1/x` between `y` and `y + 1`. -/
lemma inv_mix {y p : ℝ} (hy : 0 < y) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 / (y + p) ≤ (1 - p) / y + p / (y + 1) := by
  have h1 : 0 < y + p := by linarith
  have h2 : 0 < y + 1 := by linarith
  have e : (1 - p) / y + p / (y + 1) - 1 / (y + p) = p * (1 - p) / (y * (y + 1) * (y + p)) := by
    field_simp
    ring
  have : 0 ≤ p * (1 - p) / (y * (y + 1) * (y + p)) :=
    div_nonneg (mul_nonneg hp0 (by linarith)) (by positivity)
  linarith

variable {ι : Type*}

/-- The weight of `T ⊆ s` in the law of a sum of independent Bernoulli variables. -/
noncomputable def pbw [DecidableEq ι] (s : Finset ι) (p : ι → ℝ) (T : Finset ι) : ℝ :=
  (∏ i ∈ T, p i) * ∏ i ∈ s \ T, (1 - p i)

lemma pbw_insert_left [DecidableEq ι] {s T : Finset ι} {v : ι} (hv : v ∉ s) (hT : T ⊆ s) (p : ι → ℝ) :
    pbw (insert v s) p T = (1 - p v) * pbw s p T := by
  have hvT : v ∉ T := fun h => hv (hT h)
  have hvs : v ∉ s \ T := fun h => hv (mem_sdiff.1 h).1
  unfold pbw
  rw [insert_sdiff_of_notMem _ hvT, prod_insert hvs]
  ring

lemma pbw_insert_right [DecidableEq ι] {s T : Finset ι} {v : ι} (hv : v ∉ s) (hT : T ⊆ s) (p : ι → ℝ) :
    pbw (insert v s) p (insert v T) = p v * pbw s p T := by
  have hvT : v ∉ T := fun h => hv (hT h)
  unfold pbw
  rw [prod_insert hvT, insert_sdiff_insert, sdiff_insert_of_notMem hv]
  ring

lemma pbw_nonneg [DecidableEq ι] (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    {T : Finset ι} (hT : T ⊆ s) : 0 ≤ pbw s p T :=
  mul_nonneg (prod_nonneg fun i hi => (hp i (hT hi)).1)
    (prod_nonneg fun i hi => sub_nonneg.2 (hp i (mem_sdiff.1 hi).1).2)

/-- The weights sum to one. -/
lemma sum_pbw [DecidableEq ι] (s : Finset ι) (p : ι → ℝ) : ∑ T ∈ s.powerset, pbw s p T = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [pbw]
  | insert v s hv ih =>
    rw [sum_powerset_insert hv]
    rw [sum_congr rfl fun T hT => pbw_insert_left hv (mem_powerset.1 hT) p,
      sum_congr rfl fun T hT => pbw_insert_right hv (mem_powerset.1 hT) p, ← mul_sum, ← mul_sum, ih]
    ring

/-- Generating function: `∑_T w(T)·u^{#T} = ∏ (1 - p_i + p_i u)`. -/
lemma sum_pbw_pow [DecidableEq ι] (s : Finset ι) (p : ι → ℝ) (u : ℝ) :
    ∑ T ∈ s.powerset, pbw s p T * u ^ #T = ∏ i ∈ s, (1 - p i + p i * u) := by
  induction s using Finset.induction_on with
  | empty => simp [pbw]
  | insert v s hv ih =>
    rw [sum_powerset_insert hv, prod_insert hv]
    have L : ∑ T ∈ s.powerset, pbw (insert v s) p T * u ^ #T
        = (1 - p v) * ∑ T ∈ s.powerset, pbw s p T * u ^ #T := by
      rw [mul_sum]
      exact sum_congr rfl fun T hT => by rw [pbw_insert_left hv (mem_powerset.1 hT) p]; ring
    have R : ∑ T ∈ s.powerset, pbw (insert v s) p (insert v T) * u ^ #(insert v T)
        = p v * u * ∑ T ∈ s.powerset, pbw s p T * u ^ #T := by
      rw [mul_sum]
      exact sum_congr rfl fun T hT => by
        rw [pbw_insert_right hv (mem_powerset.1 hT) p,
          card_insert_of_notMem fun h => hv (mem_powerset.1 hT h), pow_succ]
        ring
    rw [L, R, ih]
    ring

/-- Mean: `∑_T w(T)·#T = ∑ p_i`. -/
lemma sum_pbw_card [DecidableEq ι] (s : Finset ι) (p : ι → ℝ) :
    ∑ T ∈ s.powerset, pbw s p T * (#T : ℝ) = ∑ i ∈ s, p i := by
  induction s using Finset.induction_on with
  | empty => simp [pbw]
  | insert v s hv ih =>
    rw [sum_powerset_insert hv, sum_insert hv]
    have L : ∑ T ∈ s.powerset, pbw (insert v s) p T * (#T : ℝ)
        = (1 - p v) * ∑ T ∈ s.powerset, pbw s p T * (#T : ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun T hT => by rw [pbw_insert_left hv (mem_powerset.1 hT) p]; ring
    have R : ∑ T ∈ s.powerset, pbw (insert v s) p (insert v T) * (#(insert v T) : ℝ)
        = p v * (∑ T ∈ s.powerset, pbw s p T * (#T : ℝ) + ∑ T ∈ s.powerset, pbw s p T) := by
      rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun T hT => by
        rw [pbw_insert_right hv (mem_powerset.1 hT) p,
          card_insert_of_notMem fun h => hv (mem_powerset.1 hT h)]
        push_cast
        ring
    rw [L, R, ih, sum_pbw]
    ring

/-- **The Jensen gap.** `𝔼 g(a + Z) ≥ g(a + μ) + V/(2(a + μ + 1))` with `g(z) = z log z`. -/
theorem pb_gap [DecidableEq ι] (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    ∀ a : ℝ, 0 ≤ a →
      (a + ∑ i ∈ s, p i) * log (a + ∑ i ∈ s, p i)
        + (∑ i ∈ s, p i * (1 - p i)) / (2 * (a + ∑ i ∈ s, p i + 1))
        ≤ ∑ T ∈ s.powerset, pbw s p T * ((a + #T) * log (a + #T)) := by
  induction s using Finset.induction_on with
  | empty => intro a _; simp [pbw]
  | insert v s hv ih =>
    intro a ha
    have hp' : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1 := fun i hi => hp i (mem_insert_of_mem hi)
    obtain ⟨hpv0, hpv1⟩ := hp v (mem_insert_self v s)
    rw [sum_powerset_insert hv]
    have hcard : ∀ T ∈ s.powerset, (a + (#(insert v T) : ℝ)) = (a + 1) + #T := fun T hT => by
      rw [card_insert_of_notMem fun h => hv (mem_powerset.1 hT h)]
      push_cast
      ring
    have L : ∑ T ∈ s.powerset, pbw (insert v s) p T * ((a + #T) * log (a + #T))
        = (1 - p v) * ∑ T ∈ s.powerset, pbw s p T * ((a + #T) * log (a + #T)) := by
      rw [mul_sum]
      exact sum_congr rfl fun T hT => by rw [pbw_insert_left hv (mem_powerset.1 hT) p]; ring
    have R : ∑ T ∈ s.powerset, pbw (insert v s) p (insert v T)
          * ((a + #(insert v T)) * log (a + #(insert v T)))
        = p v * ∑ T ∈ s.powerset, pbw s p T * ((a + 1 + #T) * log (a + 1 + #T)) := by
      rw [mul_sum]
      exact sum_congr rfl fun T hT => by
        rw [pbw_insert_right hv (mem_powerset.1 hT) p, hcard T hT]; ring
    rw [L, R]
    have I0 := ih hp' a ha
    have I1 := ih hp' (a + 1) (by linarith)
    rw [sum_insert hv, sum_insert hv]
    set μ := ∑ i ∈ s, p i with hμ
    set V := ∑ i ∈ s, p i * (1 - p i) with hV
    set S0 := ∑ T ∈ s.powerset, pbw s p T * ((a + #T) * log (a + #T))
    set S1 := ∑ T ∈ s.powerset, pbw s p T * ((a + 1 + #T) * log (a + 1 + #T))
    have hμ0 : 0 ≤ μ := sum_nonneg fun i hi => (hp' i hi).1
    have hV0 : 0 ≤ V := sum_nonneg fun i hi => mul_nonneg (hp' i hi).1 (sub_nonneg.2 (hp' i hi).2)
    set b := a + μ with hb
    have hb0 : 0 ≤ b := by positivity
    have e1 : a + 1 + μ = b + 1 := by rw [hb]; ring
    rw [e1] at I1
    have e2 : a + (p v + μ) = b + p v := by rw [hb]; ring
    rw [e2]
    have hS := mul_log_strong hb0 hpv0 hpv1
    have J0 := mul_le_mul_of_nonneg_left I0 (sub_nonneg.2 hpv1)
    have J1 := mul_le_mul_of_nonneg_left I1 hpv0
    -- the variance term
    have hy : 0 < b + 1 := by linarith
    have hmix := inv_mix hy hpv0 hpv1
    have hmixV : V / (2 * (b + p v + 1)) ≤ (1 - p v) * (V / (2 * (b + 1))) + p v * (V / (2 * (b + 1 + 1))) := by
      have e3 : b + p v + 1 = b + 1 + p v := by ring
      rw [e3]
      have := mul_le_mul_of_nonneg_left hmix (by positivity : (0 : ℝ) ≤ V / 2)
      calc V / (2 * (b + 1 + p v)) = V / 2 * (1 / (b + 1 + p v)) := by field_simp
        _ ≤ V / 2 * ((1 - p v) / (b + 1) + p v / (b + 1 + 1)) := this
        _ = _ := by field_simp
    have hfirst : p v * (1 - p v) / (2 * (b + p v + 1)) ≤ p v * (1 - p v) / (2 * (b + 1)) :=
      div_le_div_of_nonneg_left (mul_nonneg hpv0 (sub_nonneg.2 hpv1)) (by positivity) (by linarith)
    have esplit : (p v * (1 - p v) + V) / (2 * (b + p v + 1))
        = p v * (1 - p v) / (2 * (b + p v + 1)) + V / (2 * (b + p v + 1)) := add_div _ _ _
    rw [esplit]
    nlinarith

open Classical in
/-- **Law of a count under a product measure.** For a product of copies of a probability measure `μ`,
`#{i | σ i ∈ E i}` has the law of a sum of independent Bernoulli variables with means `μ(E i)`. -/
theorem integral_pi_count [Fintype ι] [DecidableEq ι] {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (E : ι → Set α) (hE : ∀ i, MeasurableSet (E i)) (F : ℕ → ℝ) :
    ∫ σ, F #{i | σ i ∈ E i} ∂(Measure.pi fun _ : ι => μ)
      = ∑ T ∈ (univ : Finset ι).powerset, pbw univ (fun i => μ.real (E i)) T * F #T := by
  set A : Finset ι → Set (ι → α) := fun T => Set.univ.pi fun i => if i ∈ T then E i else (E i)ᶜ with hA
  have hAmeas : ∀ T, MeasurableSet (A T) := fun T =>
    MeasurableSet.univ_pi fun i => by
      by_cases h : i ∈ T
      · simp only [if_pos h]; exact hE i
      · simp only [if_neg h]; exact (hE i).compl
  have hmem : ∀ σ T, σ ∈ A T ↔ ({i | σ i ∈ E i} : Finset ι) = T := by
    intro σ T
    simp only [hA, Set.mem_pi, Set.mem_univ, true_implies, Finset.ext_iff, mem_filter, mem_univ,
      true_and]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ T <;> simp [h]
  have hpt : ∀ σ : ι → α, F #{i | σ i ∈ E i}
      = ∑ T ∈ (univ : Finset ι).powerset, (A T).indicator (fun _ => F #T) σ := by
    intro σ
    rw [sum_eq_single ({i | σ i ∈ E i} : Finset ι)]
    · rw [Set.indicator_of_mem ((hmem σ _).2 rfl)]
    · intro T _ hT
      exact Set.indicator_of_notMem (fun h => hT ((hmem σ T).1 h).symm) _
    · intro h
      exact absurd (mem_powerset.2 (subset_univ _)) h
  simp_rw [hpt]
  rw [integral_finsetSum _ fun T _ => (integrable_const _).indicator (hAmeas T)]
  refine sum_congr rfl fun T _ => ?_
  rw [integral_indicator_const _ (hAmeas T), smul_eq_mul]
  congr 1
  rw [measureReal_def, hA, Measure.pi_pi, ENNReal.toReal_prod, pbw,
    ← prod_sdiff (subset_univ T), mul_comm]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    rw [if_pos hi]; rfl
  · refine prod_congr rfl fun i hi => ?_
    rw [if_neg (mem_sdiff.1 hi).2, ← measureReal_def, probReal_compl_eq_one_sub (hE i)]

end ReportFacts.QUpper

import ReportFacts.Centers

/-!
# Existence of the centers (`eq:centers`)

`ReportFacts.Centers` proves properties of solutions of the center equations `eq:centers`,
`y_i' = y_i·(y_i - D̄)/n` with `D̄ = n⁻¹∑_i y_i²`, but takes the solutions as given. This file proves
that a solution exists on every interval `[0,H]` for nonnegative initial data of total mass `n > 0`
(`centers_exist`).

The vector field is only locally Lipschitz, so we first solve the equation with every coordinate
clamped to `[0,n]`. That field is bounded and globally Lipschitz, so Picard–Lindelöf gives a solution on
all of `[0,H]` at once. Then we show the clamping never acts: a coordinate below `0` has derivative `0`,
and a coordinate above `n` has derivative `n - D̄ ≤ 0` (as then `D̄ ≥ n²/n = n`), so every coordinate stays
in `[0,n]`, and there the clamped field is the true one.
-/

open Set Real
open scoped NNReal

namespace ReportFacts.Centers

/-- A comparison principle: if `f(0) ≤ c` and `f' ≤ 0` wherever `f > c`, then `f ≤ c` on `[0,H]`. -/
lemma le_of_deriv_nonpos_above {f f' : ℝ → ℝ} {H c : ℝ} (hf : ContinuousOn f (Icc 0 H))
    (hf' : ∀ t ∈ Ico 0 H, HasDerivWithinAt f (f' t) (Ici t) t) (h0 : f 0 ≤ c)
    (hdec : ∀ t ∈ Ico 0 H, c < f t → f' t ≤ 0) : ∀ t ∈ Icc 0 H, f t ≤ c := by
  intro t ht
  by_contra hlt
  push Not at hlt
  set ε := (f t - c) / (2 * (t + 1)) with hε
  have ht1 : 0 < t + 1 := by linarith [ht.1]
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  have hB := image_le_of_deriv_right_lt_deriv_boundary (B := fun s => c + ε * (s + 1))
    (B' := fun _ => ε) hf hf' (by linarith)
    (fun s => by simpa using ((hasDerivAt_id s).add_const 1).const_mul ε |>.const_add c)
    (fun s hs hfs => by
      have : c < f s := by rw [hfs]; nlinarith [hs.1]
      linarith [hdec s hs this]) ht
  have : ε * (t + 1) = (f t - c) / 2 := by rw [hε]; field_simp
  linarith

variable {ι : Type*} [Fintype ι] {n H : ℝ}

/-- Clamping a real number to `[0,n]`. -/
noncomputable def clamp (n a : ℝ) : ℝ := max (min a n) 0

lemma clamp_of_mem {n a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ n) : clamp n a = a := by
  simp [clamp, min_eq_left h1, h0]

lemma clamp_mem {n a : ℝ} (hn : 0 ≤ n) : clamp n a ∈ Icc 0 n :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) hn⟩

lemma abs_clamp_sub_clamp (n a b : ℝ) : |clamp n a - clamp n b| ≤ |a - b| :=
  (abs_max_sub_max_le_abs _ _ _).trans <| (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

/-- The right-hand side of `eq:centers` as a vector field on `ℝ^ι`. -/
noncomputable def field (n : ℝ) (x : ι → ℝ) : ι → ℝ := fun i => x i * (x i - (∑ j, x j ^ 2) / n) / n

/-- The field of `eq:centers` with every coordinate first clamped to `[0,n]`. -/
noncomputable def clampedField (n : ℝ) (x : ι → ℝ) : ι → ℝ := field n (fun i => clamp n (x i))

lemma clampedField_bounded_lipschitz (n : ℝ) (hn : 0 ≤ n) :
    ∃ M K : ℝ≥0, (∀ x : ι → ℝ, ‖clampedField n x‖ ≤ M) ∧ LipschitzWith K (clampedField n (ι := ι)) := by
  set cube : Set (ι → ℝ) := Set.pi univ fun _ => Icc 0 n
  have hcube : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  have hP : ContDiff ℝ 1 (field (ι := ι) n) := by
    unfold field
    exact contDiff_pi.2 fun i => by fun_prop
  obtain ⟨K, hK⟩ := (hP.locallyLipschitz.locallyLipschitzOn (s := cube)).exists_lipschitzOnWith_of_compact
    hcube
  obtain ⟨M, hM⟩ := hcube.exists_bound_of_continuousOn hP.continuous.continuousOn
  have hmaps : ∀ x : ι → ℝ, (fun i => clamp n (x i)) ∈ cube := fun x i _ => clamp_mem hn
  have hC : LipschitzWith 1 fun x : ι → ℝ => fun i => clamp n (x i) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
      intro i
      rw [Real.dist_eq]
      exact (abs_clamp_sub_clamp n _ _).trans (by simpa [Real.dist_eq] using dist_le_pi_dist x y i)
  refine ⟨M.toNNReal, K, fun x => (hM _ (hmaps x)).trans (le_coe_toNNReal M), ?_⟩
  have := hK.comp hC.lipschitzOnWith (s := univ) (fun x _ => hmaps x)
  rw [mul_one] at this
  exact lipschitzOnWith_univ.1 this

/-- **Existence of the centers.** For `n > 0`, `H ≥ 0` and initial data `y⁰_i ≥ 0` of total mass
`∑_i y⁰_i = n`, the center equations `eq:centers` have a solution on `[0,H]` with `y_i(0) = y⁰_i`.
Every coordinate of the solution stays in `[0,n]`. -/
theorem centers_exist_mem (hn : 0 < n) (hH : 0 ≤ H) (y0 : ι → ℝ) (hpos : ∀ i, 0 ≤ y0 i)
    (hmass : ∑ i, y0 i = n) :
    ∃ y : ι → ℝ → ℝ, IsCenters n H y ∧ (∀ i, y i 0 = y0 i) ∧
      ∀ i, ∀ t ∈ Icc 0 H, y i t ∈ Icc 0 n := by
  obtain ⟨M, K, hM, hK⟩ := clampedField_bounded_lipschitz (ι := ι) n hn.le
  -- Picard–Lindelöf for the clamped field on `[0,H]`.
  have hPL : IsPicardLindelof (fun _ => clampedField n) (tmin := 0) (tmax := H)
      ⟨0, left_mem_Icc.2 hH⟩ y0 (M * ⟨H, hH⟩) 0 M K :=
    IsPicardLindelof.of_time_independent (fun x _ => hM x) hK.lipschitzOnWith
      (by simp [max_eq_left hH]; rfl)
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  simp only at hα0
  have hle : ∀ j, y0 j ≤ n := fun j => hmass ▸
    Finset.single_le_sum (fun k _ => hpos k) (Finset.mem_univ j)
  -- Coordinatewise derivatives.
  have hcoord : ∀ i, ∀ t ∈ Icc 0 H,
      HasDerivWithinAt (fun s => α s i) (clampedField n (α t) i) (Icc 0 H) t :=
    fun i t ht => hasDerivWithinAt_pi.1 (hα t ht) i
  have hright : ∀ i, ∀ t ∈ Ico 0 H,
      HasDerivWithinAt (fun s => α s i) (clampedField n (α t) i) (Ici t) t := fun i t ht =>
    (hcoord i t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hcont : ∀ i, ContinuousOn (fun s => α s i) (Icc 0 H) :=
    fun i t ht => (hcoord i t ht).continuousWithinAt
  -- The clamping never acts.
  have hmem : ∀ i, ∀ t ∈ Icc 0 H, α t i ∈ Icc 0 n := by
    intro i
    have hlow := le_of_deriv_nonpos_above (f := fun s => -α s i) (c := 0) (hcont i).neg
      (fun t ht => (hright i t ht).neg) (by simp [hα0, hpos i])
      (fun t _ hneg => by
        have : clamp n (α t i) = 0 := by
          simp only [clamp]; exact max_eq_right (min_le_of_left_le (by linarith))
        simp [clampedField, field, this])
    have hup := le_of_deriv_nonpos_above (f := fun s => α s i) (c := n) (hcont i)
      (hright i) (by simp [hα0, hle i])
      (fun t _ hbig => by
        have hci : clamp n (α t i) = n := by
          simp only [clamp]; rw [min_eq_right hbig.le]; exact max_eq_left hn.le
        have hD : n ≤ (∑ j, clamp n (α t j) ^ 2) / n := by
          rw [le_div_iff₀ hn]
          calc n * n = clamp n (α t i) ^ 2 := by rw [hci]; ring
            _ ≤ ∑ j, clamp n (α t j) ^ 2 :=
              Finset.single_le_sum (f := fun j => clamp n (α t j) ^ 2) (fun k _ => sq_nonneg _)
                (Finset.mem_univ i)
        simp only [clampedField, field, hci]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith))
          hn.le)
    exact fun t ht => ⟨by simpa using hlow t ht, hup t ht⟩
  refine ⟨fun i s => α s i, fun i t ht => ?_, fun i => by simp [hα0], hmem⟩
  have hfix : (fun j => clamp n (α t j)) = α t :=
    funext fun j => clamp_of_mem (hmem j t ht).1 (hmem j t ht).2
  have := hcoord i t ht
  rw [clampedField, hfix] at this
  simpa [field, Dbar] using this

/-- **Existence of the centers** (`eq:centers`). For `n > 0`, `H ≥ 0` and initial data `y⁰_i ≥ 0` with
`∑_i y⁰_i = n` (in the report, the initial group sizes), there are centers `y` on `[0,H]` with
`y_i(0) = y⁰_i`. -/
theorem centers_exist (hn : 0 < n) (hH : 0 ≤ H) (y0 : ι → ℝ) (hpos : ∀ i, 0 ≤ y0 i)
    (hmass : ∑ i, y0 i = n) : ∃ y : ι → ℝ → ℝ, IsCenters n H y ∧ ∀ i, y i 0 = y0 i :=
  let ⟨y, hy, h0, _⟩ := centers_exist_mem hn hH y0 hpos hmass
  ⟨y, hy, h0⟩

end ReportFacts.Centers

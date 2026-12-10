import ReportFacts.QUpper.CentersQ
import ReportFacts.CentersExist

/-!
# Existence of the `q`-centers

For `q ≥ 1`, `n > 0`, `H ≥ 0` and nonnegative initial data of total mass `n`, the `q`-center equations
`y_i' = y_i·(y_i^{q-1} - D̄)/n^{q-1}` with `D̄ = n⁻¹∑_i y_i^q` have a solution on `[0,H]` with values in `[0,n]`
(`centersQ_exist_mem`).

As in `CentersExist.lean`: solve the equation with every coordinate clamped to `[0,n]` (a bounded, globally
Lipschitz field, so Picard–Lindelöf applies on all of `[0,H]`), then show that the clamping never acts. A
coordinate below `0` has derivative `0`; a coordinate above `n` has derivative `n·(n^{q-1} - D̄)/n^{q-1} ≤ 0`,
since then `D̄ ≥ n^q/n = n^{q-1}`.
-/

open Set Real
open scoped NNReal

namespace ReportFacts.CentersQ

open ReportFacts.Centers (clamp clamp_of_mem clamp_mem abs_clamp_sub_clamp le_of_deriv_nonpos_above)

variable {ι : Type*} [Fintype ι] {n H : ℝ} {q : ℕ}

/-- The right-hand side of the `q`-center equations as a vector field on `ℝ^ι`. -/
noncomputable def fieldQ (n : ℝ) (q : ℕ) (x : ι → ℝ) : ι → ℝ :=
  fun i => x i * (x i ^ (q - 1) - (∑ j, x j ^ q) / n) / n ^ (q - 1)

/-- The field with every coordinate first clamped to `[0,n]`. -/
noncomputable def clampedFieldQ (n : ℝ) (q : ℕ) (x : ι → ℝ) : ι → ℝ := fieldQ n q (fun i => clamp n (x i))

lemma clampedFieldQ_bounded_lipschitz (n : ℝ) (q : ℕ) (hn : 0 ≤ n) :
    ∃ M K : ℝ≥0, (∀ x : ι → ℝ, ‖clampedFieldQ n q x‖ ≤ M) ∧
      LipschitzWith K (clampedFieldQ n q (ι := ι)) := by
  set cube : Set (ι → ℝ) := Set.pi univ fun _ => Icc 0 n
  have hcube : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  have hP : ContDiff ℝ 1 (fieldQ (ι := ι) n q) := by
    unfold fieldQ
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

/-- **Existence of the `q`-centers.** For `q ≥ 1`, `n > 0`, `H ≥ 0` and initial data `y⁰_i ≥ 0` with
`∑_i y⁰_i = n`, the `q`-center equations have a solution on `[0,H]` with `y_i(0) = y⁰_i`, and every coordinate
stays in `[0,n]`. -/
theorem centersQ_exist_mem (hq : 1 ≤ q) (hn : 0 < n) (hH : 0 ≤ H) (y0 : ι → ℝ) (hpos : ∀ i, 0 ≤ y0 i)
    (hmass : ∑ i, y0 i = n) :
    ∃ y : ι → ℝ → ℝ, IsCentersQ n q H y ∧ (∀ i, y i 0 = y0 i) ∧
      ∀ i, ∀ t ∈ Icc 0 H, y i t ∈ Icc 0 n := by
  obtain ⟨M, K, hM, hK⟩ := clampedFieldQ_bounded_lipschitz (ι := ι) n q hn.le
  have hPL : IsPicardLindelof (fun _ => clampedFieldQ n q) (tmin := 0) (tmax := H)
      ⟨0, left_mem_Icc.2 hH⟩ y0 (M * ⟨H, hH⟩) 0 M K :=
    IsPicardLindelof.of_time_independent (fun x _ => hM x) hK.lipschitzOnWith
      (by simp [max_eq_left hH]; rfl)
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  simp only at hα0
  have hle : ∀ j, y0 j ≤ n := fun j => hmass ▸
    Finset.single_le_sum (fun k _ => hpos k) (Finset.mem_univ j)
  have hcoord : ∀ i, ∀ t ∈ Icc 0 H,
      HasDerivWithinAt (fun s => α s i) (clampedFieldQ n q (α t) i) (Icc 0 H) t :=
    fun i t ht => hasDerivWithinAt_pi.1 (hα t ht) i
  have hright : ∀ i, ∀ t ∈ Ico 0 H,
      HasDerivWithinAt (fun s => α s i) (clampedFieldQ n q (α t) i) (Ici t) t := fun i t ht =>
    (hcoord i t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hcont : ∀ i, ContinuousOn (fun s => α s i) (Icc 0 H) :=
    fun i t ht => (hcoord i t ht).continuousWithinAt
  have hN : 0 < n ^ (q - 1) := pow_pos hn _
  have hmem : ∀ i, ∀ t ∈ Icc 0 H, α t i ∈ Icc 0 n := by
    intro i
    have hlow := le_of_deriv_nonpos_above (f := fun s => -α s i) (c := 0) (hcont i).neg
      (fun t ht => (hright i t ht).neg) (by simp [hα0, hpos i])
      (fun t _ hneg => by
        have : clamp n (α t i) = 0 := by
          simp only [clamp]; exact max_eq_right (min_le_of_left_le (by linarith))
        simp [clampedFieldQ, fieldQ, this])
    have hup := le_of_deriv_nonpos_above (f := fun s => α s i) (c := n) (hcont i)
      (hright i) (by simp [hα0, hle i])
      (fun t _ hbig => by
        have hci : clamp n (α t i) = n := by
          simp only [clamp]; rw [min_eq_right hbig.le]; exact max_eq_left hn.le
        have hD : n ^ (q - 1) ≤ (∑ j, clamp n (α t j) ^ q) / n := by
          rw [le_div_iff₀ hn]
          calc n ^ (q - 1) * n = clamp n (α t i) ^ q := by
                rw [hci, ← pow_succ, Nat.sub_add_cancel hq]
            _ ≤ ∑ j, clamp n (α t j) ^ q :=
              Finset.single_le_sum (f := fun j => clamp n (α t j) ^ q)
                (fun k _ => pow_nonneg (clamp_mem hn.le).1 _) (Finset.mem_univ i)
        simp only [clampedFieldQ, fieldQ, hci]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith))
          hN.le)
    exact fun t ht => ⟨by simpa using hlow t ht, hup t ht⟩
  refine ⟨fun i s => α s i, fun i t ht => ?_, fun i => by simp [hα0], hmem⟩
  have hfix : (fun j => clamp n (α t j)) = α t :=
    funext fun j => clamp_of_mem (hmem j t ht).1 (hmem j t ht).2
  have := hcoord i t ht
  rw [clampedFieldQ, hfix] at this
  simpa [fieldQ, DbarQ] using this

/-- **Existence of the `q`-centers**, without the range statement. -/
theorem centersQ_exist (hq : 1 ≤ q) (hn : 0 < n) (hH : 0 ≤ H) (y0 : ι → ℝ) (hpos : ∀ i, 0 ≤ y0 i)
    (hmass : ∑ i, y0 i = n) : ∃ y : ι → ℝ → ℝ, IsCentersQ n q H y ∧ ∀ i, y i 0 = y0 i :=
  let ⟨y, hy, h0, _⟩ := centersQ_exist_mem hq hn hH y0 hpos hmass
  ⟨y, hy, h0⟩

end ReportFacts.CentersQ

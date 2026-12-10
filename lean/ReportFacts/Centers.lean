import Mathlib

/-!
# The centers (`eq:centers`)

Functions `y_i` on `[0,H]` are centers if `y_i' = y_i·(y_i - D̄)/n` with `D̄ = n⁻¹∑_i y_i²`. The report
(Appendix, paragraph "The centers") states:

* the difference of two centers satisfies `(y_i - y_j)' = (y_i - y_j)·(y_i + y_j - D̄)/n`, so the initial
  order is preserved (`centers_mono`);
* each coordinate has the form `y_i' = y_i·(y_i - D̄)/n`, so nonnegativity is preserved (`centers_nonneg`);
* the total mass satisfies `Σ' = D̄·(1 - Σ/n)`, so mass `n` is preserved (`centers_mass`);
* while all centers are at most `b`, `y_i(t) ≤ y_i(0)·e^{bt/n}` (`centers_growth`).

All four come from one fact: a solution of `z' = z·g` with `g` bounded that vanishes once stays zero
(Grönwall), so by the intermediate value theorem it cannot change sign.

Existence of centers is proved in `CentersExist.lean`; the lemmas here take the centers as given.
-/

open Set Real

namespace ReportFacts.Centers

/-- A solution of `z' = z·g` with `|g| ≤ K` that starts at `0` stays `0` (Grönwall). -/
lemma zero_of_linear {z g : ℝ → ℝ} {a b K : ℝ} (hc : ContinuousOn z (Icc a b))
    (hz : ∀ t ∈ Ico a b, HasDerivWithinAt z (z t * g t) (Ici t) t) (hK : ∀ t ∈ Icc a b, |g t| ≤ K)
    (ha : z a = 0) : ∀ t ∈ Icc a b, z t = 0 := by
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (ε := 0) (δ := 0) (K := K) hc hz
    (by simp [ha]) (fun s hs => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right (hK s (Ico_subset_Icc_self hs)) (abs_nonneg _)) t ht
  rw [gronwallBound_ε0_δ0] at h
  exact norm_le_zero_iff.1 h

/-- A solution of `z' = z·g` with `g` bounded keeps the sign of `z(0) ≥ 0`. -/
lemma nonneg_of_linear {z g : ℝ → ℝ} {H K : ℝ} (hc : ContinuousOn z (Icc 0 H))
    (hz : ∀ t ∈ Ico 0 H, HasDerivWithinAt z (z t * g t) (Ici t) t) (hK : ∀ t ∈ Icc 0 H, |g t| ≤ K)
    (h0 : 0 ≤ z 0) : ∀ t ∈ Icc 0 H, 0 ≤ z t := by
  intro t ht
  by_contra hneg
  push Not at hneg
  -- A zero `s ∈ [0,t]`.
  obtain ⟨s, hs, hzs⟩ := intermediate_value_Icc' ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
    ⟨hneg.le, h0⟩
  have hsub : Icc s t ⊆ Icc 0 H := Icc_subset_Icc hs.1 ht.2
  have := zero_of_linear (a := s) (b := t) (hc.mono hsub)
    (fun r hr => hz r ⟨hs.1.trans hr.1, hr.2.trans_le ht.2⟩) (fun r hr => hK r (hsub hr)) hzs t
    ⟨hs.2, le_rfl⟩
  linarith

variable {ι : Type*} [Fintype ι]

/-- `D̄ = n⁻¹∑_i y_i²`. -/
noncomputable def Dbar (n : ℝ) (y : ι → ℝ → ℝ) (t : ℝ) : ℝ := (∑ i, y i t ^ 2) / n

/-- The center equations `y_i' = y_i·(y_i - D̄)/n` on `[0,H]`. -/
def IsCenters (n H : ℝ) (y : ι → ℝ → ℝ) : Prop :=
  ∀ i, ∀ t ∈ Icc 0 H, HasDerivWithinAt (y i) (y i t * (y i t - Dbar n y t) / n) (Icc 0 H) t

variable {n H : ℝ} {y : ι → ℝ → ℝ}

lemma IsCenters.continuousOn (hy : IsCenters n H y) (i : ι) : ContinuousOn (y i) (Icc 0 H) :=
  fun t ht => (hy i t ht).continuousWithinAt

lemma IsCenters.dbar_continuousOn (hy : IsCenters n H y) : ContinuousOn (Dbar n y) (Icc 0 H) :=
  (continuousOn_finsetSum _ fun i _ => (hy.continuousOn i).pow 2).div_const _

lemma IsCenters.right (hy : IsCenters n H y) (i : ι) {t : ℝ} (ht : t ∈ Ico 0 H) :
    HasDerivWithinAt (y i) (y i t * (y i t - Dbar n y t) / n) (Ici t) t :=
  (hy i t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- A function continuous on `[0,H]` is bounded there. -/
lemma bounded_on {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 H)) : ∃ K, ∀ t ∈ Icc 0 H, |g t| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ⟨K, fun t ht => by simpa [Real.norm_eq_abs] using hK t ht⟩

/-- Centers stay nonnegative. -/
theorem centers_nonneg (hy : IsCenters n H y) (i : ι) (h0 : 0 ≤ y i 0) :
    ∀ t ∈ Icc 0 H, 0 ≤ y i t := by
  obtain ⟨K, hK⟩ := bounded_on (g := fun t => (y i t - Dbar n y t) / n)
    (((hy.continuousOn i).sub hy.dbar_continuousOn).div_const n)
  exact nonneg_of_linear (hy.continuousOn i)
    (fun t ht => by simpa only [mul_div_assoc] using hy.right i ht) hK h0

/-- **Centers keep their initial order.** -/
theorem centers_mono (hy : IsCenters n H y) {i j : ι} (h0 : y i 0 ≤ y j 0) :
    ∀ t ∈ Icc 0 H, y i t ≤ y j t := by
  obtain ⟨K, hK⟩ := bounded_on (g := fun t => (y i t + y j t - Dbar n y t) / n)
    ((((hy.continuousOn i).add (hy.continuousOn j)).sub hy.dbar_continuousOn).div_const n)
  have h := nonneg_of_linear (z := fun t => y j t - y i t) ((hy.continuousOn j).sub (hy.continuousOn i))
    (fun t ht => by
      convert (hy.right j ht).sub (hy.right i ht) using 1
      ring) hK (by simpa using h0)
  exact fun t ht => sub_nonneg.1 (h t ht)

/-- **Centers keep their mass.** If `∑_i y_i(0) = n` (and `n ≠ 0`), then `∑_i y_i(t) = n`. -/
theorem centers_mass (hy : IsCenters n H y) (hn : n ≠ 0) (h0 : ∑ i, y i 0 = n) :
    ∀ t ∈ Icc 0 H, ∑ i, y i t = n := by
  obtain ⟨K, hK⟩ := bounded_on (g := fun t => -(Dbar n y t / n)) (hy.dbar_continuousOn.div_const n).neg
  have hc : ContinuousOn (fun t => ∑ i, y i t - n) (Icc 0 H) :=
    (continuousOn_finsetSum _ fun i _ => hy.continuousOn i).sub continuousOn_const
  have h := zero_of_linear (z := fun t => ∑ i, y i t - n) (g := fun t => -(Dbar n y t / n)) hc
    (fun t ht => by
      have hs := (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => hy.right i ht).sub_const n
      convert hs using 1
      have hDdef : Dbar n y t * n = ∑ i, y i t ^ 2 := by rw [Dbar]; field_simp
      have hsum : ∑ i, y i t * (y i t - Dbar n y t) / n
          = ((∑ i, y i t ^ 2) - Dbar n y t * ∑ i, y i t) / n := by
        rw [← Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, ← hDdef]
      field_simp
      ring) hK (by simp [h0])
  exact fun t ht => sub_eq_zero.1 (h t ht)

/-- **Growth bound.** For centers of mass `n > 0` with nonnegative starts, on an initial interval `[0,T]` where
all centers are at most `b`, `y_i(t) ≤ y_i(0)·e^{bt/n}`. -/
theorem centers_growth (hy : IsCenters n H y) (hn : 0 < n) (hpos : ∀ i, 0 ≤ y i 0)
    (hmass : ∑ i, y i 0 = n) {T b : ℝ} (hT : T ≤ H) (hb : ∀ t ∈ Icc 0 T, ∀ i, y i t ≤ b) (i : ι) :
    ∀ t ∈ Icc 0 T, y i t ≤ y i 0 * exp (b * t / n) := by
  have hsub : Icc 0 T ⊆ Icc 0 H := Icc_subset_Icc_right hT
  have hnn : ∀ t ∈ Icc 0 T, ∀ j, 0 ≤ y j t := fun t ht j => centers_nonneg hy j (hpos j) t (hsub ht)
  have hD : ∀ t ∈ Icc 0 T, 0 ≤ Dbar n y t ∧ Dbar n y t ≤ b := by
    intro t ht
    have hm := centers_mass hy hn.ne' hmass t (hsub ht)
    refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) hn.le, ?_⟩
    rw [Dbar, div_le_iff₀ hn]
    calc ∑ j, y j t ^ 2 ≤ ∑ j, b * y j t := Finset.sum_le_sum fun j _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hb t ht j) (hnn t ht j)
      _ = b * n := by rw [← Finset.mul_sum, hm]
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (ε := 0) (δ := |y i 0|) (K := b / n)
    ((hy.continuousOn i).mono hsub)
    (fun s hs => (hy.right i ⟨hs.1, hs.2.trans_le hT⟩).mono (Ici_subset_Ici.2 le_rfl)) le_rfl
    (fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      have h1 := hnn s hs' i
      have h2 := hb s hs' i
      obtain ⟨hD0, hD1⟩ := hD s hs'
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_zero, abs_of_nonneg h1, abs_div, abs_mul,
        abs_of_nonneg h1, abs_of_pos hn, div_mul_eq_mul_div, mul_comm (b) (y i s)]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h1) hn.le
      rw [abs_le]; constructor <;> linarith) t ht
  rw [gronwallBound_ε0, Real.norm_eq_abs, abs_of_nonneg (hpos i), sub_zero] at h
  rw [abs_of_nonneg (hnn t ht i)] at h
  calc y i t ≤ y i 0 * exp (b / n * t) := h
    _ = y i 0 * exp (b * t / n) := by ring_nf

/-- **One round of the centers.** If on `[t, t+1] ⊆ [0,H]` all centers lie in `[0,b]` and have mass `n > 0`, then
`|y_i(t+1) - y_i(t) - y_i(t)·(y_i(t) - D̄_t)/n| ≤ 5b³/n²`. -/
theorem centers_step (hy : IsCenters n H y) (hn : 0 < n) {t b : ℝ} (ht0 : 0 ≤ t) (htH : t + 1 ≤ H)
    (hb : ∀ s ∈ Icc t (t + 1), ∀ j, 0 ≤ y j s ∧ y j s ≤ b) (hmass : ∀ s ∈ Icc t (t + 1), ∑ j, y j s = n)
    (i : ι) : |y i (t + 1) - y i t - y i t * (y i t - Dbar n y t) / n| ≤ 5 * b ^ 3 / n ^ 2 := by
  have hsub : Icc t (t + 1) ⊆ Icc 0 H := Icc_subset_Icc ht0 htH
  have htt : t ∈ Icc t (t + 1) := ⟨le_rfl, by linarith⟩
  have hb0 : 0 ≤ b := (hb t htt i).1.trans (hb t htt i).2
  have hD : ∀ s ∈ Icc t (t + 1), 0 ≤ Dbar n y s ∧ Dbar n y s ≤ b := by
    intro s hs
    refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) hn.le, ?_⟩
    rw [Dbar, div_le_iff₀ hn]
    calc ∑ j, y j s ^ 2 ≤ ∑ j, b * y j s := Finset.sum_le_sum fun j _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hb s hs j).2 (hb s hs j).1
      _ = b * n := by rw [← Finset.mul_sum, hmass s hs]
  have hright : ∀ j, ∀ s ∈ Ico t (t + 1),
      HasDerivWithinAt (y j) (y j s * (y j s - Dbar n y s) / n) (Ici s) s := fun j s hs =>
    hy.right j ⟨ht0.trans hs.1, hs.2.trans_le htH⟩
  -- Each center moves at speed at most `b²/n`.
  have hmove : ∀ j, ∀ s ∈ Icc t (t + 1), |y j s - y j t| ≤ b ^ 2 / n * (s - t) := by
    intro j
    have := norm_image_sub_le_of_norm_deriv_right_le_segment ((hy.continuousOn j).mono hsub)
      (hright j) (C := b ^ 2 / n) (fun s hs => by
        have hs' := Ico_subset_Icc_self hs
        obtain ⟨h1, h2⟩ := hb s hs' j
        obtain ⟨h3, h4⟩ := hD s hs'
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hn, abs_mul, abs_of_nonneg h1]
        refine div_le_div_of_nonneg_right ?_ hn.le
        rw [sq]
        exact mul_le_mul h2 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hb0)
    simpa [Real.norm_eq_abs] using this
  -- `D̄` moves at speed at most `2b²/n`.
  have hDmove : ∀ s ∈ Icc t (t + 1), |Dbar n y s - Dbar n y t| ≤ 2 * b ^ 2 / n * (s - t) := by
    intro s hs
    rw [Dbar, Dbar, ← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn, ← Finset.sum_sub_distrib]
    calc |∑ j, (y j s ^ 2 - y j t ^ 2)| ≤ ∑ j, |y j s ^ 2 - y j t ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, b ^ 2 / n * (s - t) * (y j s + y j t) := Finset.sum_le_sum fun j _ => by
          rw [show y j s ^ 2 - y j t ^ 2 = (y j s - y j t) * (y j s + y j t) by ring, abs_mul,
            abs_of_nonneg (add_nonneg (hb s hs j).1 (hb t htt j).1)]
          exact mul_le_mul_of_nonneg_right (hmove j s hs) (add_nonneg (hb s hs j).1 (hb t htt j).1)
      _ = 2 * b ^ 2 / n * (s - t) * n := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hmass s hs, hmass t htt]; ring
  -- The remainder.
  set F : ℝ → ℝ := fun s => y i s * (y i s - Dbar n y s) / n
  set g : ℝ → ℝ := fun s => y i s - y i t - (s - t) * F t
  have hg := norm_image_sub_le_of_norm_deriv_right_le_segment (f := g)
    (f' := fun s => F s - F t) (C := 5 * b ^ 3 / n ^ 2)
    ((((hy.continuousOn i).mono hsub).sub continuousOn_const).sub
      ((continuousOn_id.sub continuousOn_const).mul continuousOn_const))
    (fun s hs => by
      have h1 := ((hright i s hs).sub_const (y i t)).sub
        (((hasDerivWithinAt_id s (Ici s)).sub_const t).mul_const (F t))
      convert h1 using 1
      · funext u; simp [g, F]
      · simp [F])
    (fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      have hst : s - t ≤ 1 := by linarith [hs.2]
      have hst0 : 0 ≤ s - t := by linarith [hs.1]
      obtain ⟨a1, a2⟩ := hb s hs' i
      obtain ⟨c1, c2⟩ := hb t htt i
      obtain ⟨d1, d2⟩ := hD s hs'
      have hm := hmove i s hs'
      have hdm := hDmove s hs'
      have hm' : |y i s - y i t| ≤ b ^ 2 / n := hm.trans (by
        have : 0 ≤ b ^ 2 / n := by positivity
        nlinarith)
      have hdm' : |Dbar n y s - Dbar n y t| ≤ 2 * b ^ 2 / n := hdm.trans (by
        have : 0 ≤ 2 * b ^ 2 / n := by positivity
        nlinarith)
      rw [Real.norm_eq_abs]
      simp only [F]
      rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn]
      have hsplit : y i s * (y i s - Dbar n y s) - y i t * (y i t - Dbar n y t)
          = (y i s - y i t) * (y i s + y i t - Dbar n y s) - y i t * (Dbar n y s - Dbar n y t) := by ring
      rw [hsplit]
      have e1 : |(y i s - y i t) * (y i s + y i t - Dbar n y s)| ≤ b ^ 2 / n * (2 * b) := by
        rw [abs_mul]
        exact mul_le_mul hm' (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
      have e2 : |y i t * (Dbar n y s - Dbar n y t)| ≤ b * (2 * b ^ 2 / n) := by
        rw [abs_mul, abs_of_nonneg c1]
        exact mul_le_mul c2 hdm' (abs_nonneg _) hb0
      calc |(y i s - y i t) * (y i s + y i t - Dbar n y s) - y i t * (Dbar n y s - Dbar n y t)|
          ≤ |(y i s - y i t) * (y i s + y i t - Dbar n y s)| + |y i t * (Dbar n y s - Dbar n y t)| :=
            abs_sub _ _
        _ ≤ b ^ 2 / n * (2 * b) + b * (2 * b ^ 2 / n) := add_le_add e1 e2
        _ ≤ 5 * b ^ 3 / n ^ 2 * n := by
            rw [show 5 * b ^ 3 / n ^ 2 * n = 5 * b ^ 3 / n by field_simp]
            rw [show b ^ 2 / n * (2 * b) + b * (2 * b ^ 2 / n) = 4 * b ^ 3 / n by ring]
            exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hb0 3]) hn.le)
    (t + 1) ⟨by linarith, le_rfl⟩
  simp only [g, Real.norm_eq_abs, sub_self, sub_zero, zero_mul] at hg
  simpa [F, show t + 1 - t = 1 by ring] using hg

end ReportFacts.Centers

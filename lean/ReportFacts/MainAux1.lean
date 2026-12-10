import ReportFacts.Tilt
import ReportFacts.SupportIncrement
import ReportFacts.LargeCenter
import ReportFacts.Moments
import ReportFacts.CentersExist

/-!
# Deterministic glue for Theorem `thm:main`

* `quantile_spec`: the size `j₀` of Section `sec:trials`, the largest `j` such that the groups with at least
  `j` holders hold at least `n/log n` agents, and a group `i₀` with exactly `j₀` holders.
* `dbar_le_trials`: the bound `D̄_t ≤ N̄_{i₀}(t) + C₁` of Section `sec:trials`, from the order, mass and
  growth facts about the centers.
* `first_hit`: in the branch "some center reaches `3V log n` by `H`", an integer time `H' ≥ 1` up to which
  all centers stay below the level and at which some center is within `1` of it (used for Lemma
  `lem:largecenter`, whose hypotheses are at an integer time).
* `avoid_congr`: the avoidance probabilities of Lemma `lem:witness` only use the schedule up to the horizon.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.Main

open TwoChoices Centers

variable {n : ℕ}

/-- The number of agents in groups with at least `j` holders. -/
noncomputable def upperMass (c : Config n) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => j ≤ size n i c), (size n i c : ℝ)

lemma upperMass_one (c : Config n) : upperMass c 1 = n := by
  unfold upperMass
  rw [Finset.sum_filter, ← sum_size n c]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · have : size n i c = 0 := by omega
    simp [this]

lemma upperMass_nonneg (c : Config n) (j : ℕ) : 0 ≤ upperMass c j :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma upperMass_big (c : Config n) {j : ℕ} (hj : n < j) : upperMass c j = 0 := by
  unfold upperMass
  rw [Finset.sum_eq_zero]
  intro i hi
  have := (Finset.mem_filter.1 hi).2
  have := size_le n i c
  omega

open Classical in
/-- The size `j₀` of Section `sec:trials`: the largest `j ≤ n` with `upperMass c j ≥ n/log n`. -/
noncomputable def quantile (c : Config n) : ℕ :=
  Nat.findGreatest (fun j => (n : ℝ) / log n ≤ upperMass c j) n

/-- **The size `j₀` of Section `sec:trials`.** If `n ≥ 1` and `log n ≥ 1`, then `j₀ ≥ 1`, the groups with at least
`j₀` holders hold at least `n/log n` agents, those with more than `j₀` hold fewer, and some group has exactly `j₀`
holders. -/
lemma quantile_spec (c : Config n) (hn : 1 ≤ n) (hℓ : 1 ≤ log n) :
    1 ≤ quantile c ∧ (n : ℝ) / log n ≤ upperMass c (quantile c) ∧
      upperMass c (quantile c + 1) < (n : ℝ) / log n ∧ ∃ i₀, size n i₀ c = quantile c := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓ0 : 0 < log (n : ℝ) := by linarith
  have h1 : (n : ℝ) / log n ≤ upperMass c 1 := by
    rw [upperMass_one]; exact div_le_self hnpos.le hℓ
  have hge : 1 ≤ quantile c := Nat.le_findGreatest hn h1
  have hspec : (n : ℝ) / log n ≤ upperMass c (quantile c) :=
    Nat.findGreatest_spec (P := fun j => (n : ℝ) / log n ≤ upperMass c j) hn h1
  have hnext : upperMass c (quantile c + 1) < (n : ℝ) / log n := by
    by_cases hle : quantile c + 1 ≤ n
    · exact lt_of_not_ge (Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle)
    · rw [upperMass_big c (by omega)]; positivity
  refine ⟨hge, hspec, hnext, ?_⟩
  by_contra hno
  push Not at hno
  have heq : upperMass c (quantile c) = upperMass c (quantile c + 1) := by
    unfold upperMass
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := hno i
    omega
  linarith

/-- The groups with at least `j₀` holders number at least `upperMass/M`, where `M` bounds every size. -/
lemma card_ge (c : Config n) (j : ℕ) {M : ℝ} (hM : ∀ i, (size n i c : ℝ) ≤ M) :
    upperMass c j ≤ (Finset.univ.filter (fun i => j ≤ size n i c)).card * M := by
  unfold upperMass
  calc ∑ i ∈ Finset.univ.filter (fun i => j ≤ size n i c), (size n i c : ℝ)
      ≤ ∑ i ∈ Finset.univ.filter (fun i => j ≤ size n i c), M := Finset.sum_le_sum fun i _ => hM i
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **The bound on `D̄` of Section `sec:trials`.** Let `y` be centers on `[0,H]` from the initial sizes of `c`, all
at most `b` there, and let `i₀` have `j₀` holders. Groups with at most `j₀` holders keep their centers below that of
`i₀`, and the others grow by at most `e^{bH/n}`. So `D̄_t ≤ y_{i₀}(t) + b·e^{bH/n}·m/n`, where `m` is the number of
agents in groups with more than `j₀` holders. -/
lemma dbar_le_trials {H b : ℝ} (hn : 0 < n) (hb0 : 0 ≤ b) (y : Fin n → ℝ → ℝ)
    (hy : IsCenters (n : ℝ) H y) (c : Config n) (hy0 : ∀ i, y i 0 = size n i c)
    (hb : ∀ t ∈ Icc 0 H, ∀ i, y i t ≤ b) {j₀ : ℕ} {i₀ : Fin n} (hi₀ : size n i₀ c = j₀) :
    ∀ t ∈ Icc 0 H, Dbar (n : ℝ) y t ≤ y i₀ t + b * exp (b * H / n) * upperMass c (j₀ + 1) / n := by
  intro t ht
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : ∀ i, 0 ≤ y i 0 := fun i => by rw [hy0]; exact Nat.cast_nonneg _
  have hmass0 : ∑ i, y i 0 = n := by simp_rw [hy0]; exact sum_size n c
  have hmass := centers_mass hy hnR.ne' hmass0 t ht
  have hnn : ∀ i, 0 ≤ y i t := fun i => centers_nonneg hy i (hpos i) t ht
  set E := b * exp (b * H / n)
  have hE0 : 0 ≤ E := by positivity
  have hpt : ∀ i, y i t ^ 2 ≤ y i₀ t * y i t +
      E * (if j₀ + 1 ≤ size n i c then (size n i c : ℝ) else 0) := by
    intro i
    by_cases hi : j₀ + 1 ≤ size n i c
    · simp only [hi, ite_true]
      have hg := centers_growth hy hnR hpos hmass0 le_rfl hb i t ht
      rw [hy0] at hg
      have hexp : exp (b * t / n) ≤ exp (b * H / n) := by
        apply exp_le_exp.2
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hb0) hnR.le
      have h1 : y i t ^ 2 ≤ b * y i t := by nlinarith [hb t ht i, hnn i]
      have h2 : b * y i t ≤ E * size n i c := by
        calc b * y i t ≤ b * ((size n i c : ℝ) * exp (b * H / n)) :=
              mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _))) hb0
          _ = E * size n i c := by ring
      nlinarith [hnn i, hnn i₀]
    · simp only [hi, ite_false, mul_zero, add_zero]
      have hle : y i 0 ≤ y i₀ 0 := by rw [hy0, hy0, hi₀]; exact_mod_cast (by omega : size n i c ≤ j₀)
      have := centers_mono hy hle t ht
      nlinarith [hnn i]
  have hsum : ∑ i, y i t ^ 2 ≤ y i₀ t * n + E * upperMass c (j₀ + 1) := by
    calc ∑ i, y i t ^ 2 ≤ ∑ i, (y i₀ t * y i t +
          E * (if j₀ + 1 ≤ size n i c then (size n i c : ℝ) else 0)) := Finset.sum_le_sum fun i _ => hpt i
      _ = y i₀ t * ∑ i, y i t + E * upperMass c (j₀ + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, upperMass, Finset.sum_filter]
      _ = _ := by rw [hmass]
  unfold Dbar
  rw [div_le_iff₀ hnR]
  have : (y i₀ t + E * upperMass c (j₀ + 1) / n) * n = y i₀ t * n + E * upperMass c (j₀ + 1) := by
    field_simp
  rw [this]
  exact hsum

/-- `D̄ ≤ b` when all centers lie in `[0,b]` and the mass is `n`. -/
lemma dbar_le_of_le {n b : ℝ} (hn : 0 < n) {z : Fin m → ℝ} (h0 : ∀ i, 0 ≤ z i) (hb : ∀ i, z i ≤ b)
    (hm : ∑ i, z i = n) : (∑ i, z i ^ 2) / n ≤ b := by
  rw [div_le_iff₀ hn]
  calc ∑ i, z i ^ 2 ≤ ∑ i, b * z i := Finset.sum_le_sum fun i _ => by nlinarith [h0 i, hb i]
    _ = b * n := by rw [← Finset.mul_sum, hm]

/-- **The first hit of a large center at an integer time.** Let `y` be centers on `[0,H]` with nonnegative start
of mass `n`, all starting below `b - 1`, with `b² ≤ n`. If some center reaches `b` by `H`, there is an integer
`1 ≤ H' ≤ H` such that all centers are at most `b` on `[0,H']` and some center is at least `b - 1` at `H'`. -/
lemma first_hit {H b : ℝ} (hn : 0 < n) (y : Fin n → ℝ → ℝ) (hy : IsCenters (n : ℝ) H y)
    (hpos : ∀ i, 0 ≤ y i 0) (hmass : ∑ i, y i 0 = n) (hstart : ∀ i, y i 0 < b - 1) (hbn : b ^ 2 ≤ n)
    (hex : ∃ t ∈ Icc 0 H, ∃ i, b ≤ y i t) :
    ∃ H' : ℕ, 1 ≤ H' ∧ (H' : ℝ) ≤ H ∧ (∀ t ∈ Icc 0 (H' : ℝ), ∀ i, y i t ≤ b) ∧ ∃ i₀, b - 1 ≤ y i₀ H' := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨t₀, ht₀, i₀', hi₀'⟩ := hex
  have hb1 : 1 < b := by linarith [hpos i₀', hstart i₀']
  set S : Set ℝ := ⋃ i, Icc 0 H ∩ y i ⁻¹' Ici b with hS
  have hSc : IsClosed S := isClosed_iUnion_of_finite fun i =>
    (hy.continuousOn i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨t₀, mem_iUnion.2 ⟨i₀', ht₀, hi₀'⟩⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 ht; exact hi.1.1⟩
  set t₁ := sInf S
  have ht₁S : t₁ ∈ S := hSc.csInf_mem hSne hSbdd
  obtain ⟨i₁, ht₁H, hi₁⟩ := mem_iUnion.1 ht₁S
  have hi₁' : b ≤ y i₁ t₁ := hi₁
  have ht₁le : ∀ t ∈ S, t₁ ≤ t := fun t ht => csInf_le hSbdd ht
  have hsub : Icc 0 t₁ ⊆ Icc 0 H := Icc_subset_Icc_right ht₁H.2
  -- All centers stay at most `b` on `[0, t₁]`.
  have hbelow : ∀ t ∈ Icc 0 t₁, ∀ i, y i t ≤ b := by
    intro t ht i
    by_contra hgt
    push Not at hgt
    have hc : ContinuousOn (y i) (Icc 0 t) := (hy.continuousOn i).mono
      (Icc_subset_Icc_right (ht.2.trans ht₁H.2))
    obtain ⟨s, hs, hys⟩ := intermediate_value_Icc ht.1 hc ⟨by linarith [hstart i], hgt.le⟩
    have hsS : s ∈ S := mem_iUnion.2 ⟨i, ⟨hs.1, hs.2.trans (ht.2.trans ht₁H.2)⟩, by
      show b ≤ y i s; rw [hys]⟩
    have h1 := ht₁le s hsS
    have hst : s = t := le_antisymm hs.2 (ht.2.trans h1)
    rw [hst] at hys
    linarith
  -- Derivative bound on `[0, t₁]`.
  have hnn : ∀ t ∈ Icc 0 t₁, ∀ i, 0 ≤ y i t := fun t ht i => centers_nonneg hy i (hpos i) t (hsub ht)
  have hD : ∀ t ∈ Icc 0 t₁, 0 ≤ Dbar (n : ℝ) y t ∧ Dbar (n : ℝ) y t ≤ b := fun t ht =>
    ⟨by unfold Dbar; positivity,
      dbar_le_of_le hnR (hnn t ht) (hbelow t ht) (centers_mass hy hnR.ne' hmass t (hsub ht))⟩
  have hlip : ∀ i, ∀ s ∈ Icc 0 t₁, ∀ t ∈ Icc 0 t₁, |y i t - y i s| ≤ b ^ 2 / n * |t - s| := by
    intro i s hs t ht
    have := (convex_Icc (0 : ℝ) t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := y i) (f' := fun u => y i u * (y i u - Dbar (n : ℝ) y u) / n) (C := b ^ 2 / n)
      (fun u hu => (hy i u (hsub hu)).mono hsub) (fun u hu => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hnR]
        apply div_le_div_of_nonneg_right _ hnR.le
        rw [abs_mul]
        have h1 := hnn u hu i; have h2 := hbelow u hu i; have h3 := hD u hu
        have : |y i u - Dbar (n : ℝ) y u| ≤ b := abs_le.2 ⟨by linarith, by linarith⟩
        rw [abs_of_nonneg h1, sq]
        exact mul_le_mul h2 this (abs_nonneg _) (by linarith)) hs ht
    simpa [Real.norm_eq_abs] using this
  have hq : b ^ 2 / n ≤ 1 := (div_le_one hnR).2 hbn
  have hq0 : 0 ≤ b ^ 2 / n := by positivity
  have ht₁0 : 0 ≤ t₁ := ht₁H.1
  have hmem0 : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht₁0⟩
  have hmem1 : t₁ ∈ Icc 0 t₁ := ⟨ht₁0, le_rfl⟩
  -- `t₁ > 1`.
  have ht₁1 : 1 < t₁ := by
    have h := hlip i₁ 0 hmem0 t₁ hmem1
    rw [sub_zero, abs_of_nonneg ht₁0] at h
    have h2 : y i₁ t₁ - y i₁ 0 ≤ t₁ := (le_abs_self _).trans (h.trans (by nlinarith))
    linarith [hstart i₁, hi₁']
  refine ⟨⌊t₁⌋₊, Nat.le_floor (by exact_mod_cast ht₁1.le), (Nat.floor_le ht₁0).trans ht₁H.2,
    fun t ht i => hbelow t ⟨ht.1, ht.2.trans (Nat.floor_le ht₁0)⟩ i, i₁, ?_⟩
  have hfl : ((⌊t₁⌋₊ : ℕ) : ℝ) ∈ Icc 0 t₁ := ⟨Nat.cast_nonneg _, Nat.floor_le ht₁0⟩
  have h := hlip i₁ _ hfl t₁ hmem1
  have hd : |t₁ - ⌊t₁⌋₊| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [Nat.floor_le ht₁0])]
    linarith [Nat.lt_floor_add_one t₁]
  have h3 : y i₁ t₁ - y i₁ ⌊t₁⌋₊ ≤ 1 := (le_abs_self _).trans (h.trans (by nlinarith [abs_nonneg (t₁ - ⌊t₁⌋₊)]))
  linarith [hi₁']

/-- The avoidance probabilities of Lemma `lem:witness` only use the schedule at times `≤ H`. -/
lemma avoid_congr [NeZero n] {J H : ℕ} {d d' : ℕ → ℝ} (h : ∀ t ≤ H, d t = d' t) (k : ℕ) :
    avoid (n := n) J H d k = avoid (n := n) J H d' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext j
    simp only [avoid, ih, h (H - (k + 1)) (Nat.sub_le _ _)]

end ReportFacts.Main

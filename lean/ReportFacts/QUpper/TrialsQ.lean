import ReportFacts.QUpper.CentersQ
import ReportFacts.QUpper.WitnessQ
import ReportFacts.MainAux1

/-!
# The branch "many trials" (Section `sec:trials`) at power `q`

* `dbarQ_le_trials`: with centers from the initial sizes, all at most `b` on `[0,H]`, and `i₀` of size `j₀`,
  `D̄_t ≤ y_{i₀}(t)^{q-1} + b^{q-1}e^{b^{q-1}H/N}·m/n`, `m` the agents in groups above `j₀`, `N = n^{q-1}`.
* `firstQ_hit`: the first integer time at which a large center is reached.
* `trials_at_q`: given the conclusions of Lemma `lem:tilt` and of tracking at one `n`, `ℙ(T_J > H) ≤ 1/n + E_tr`.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.QSample

open ReportFacts.CentersQ ReportFacts.Main

variable {n q : ℕ}

/-- **The bound on `D̄` of Section `sec:trials`, at power `q`.** -/
lemma dbarQ_le_trials (hq : 1 ≤ q) {H b : ℝ} (hn : 0 < n) (hb0 : 0 ≤ b) (y : Fin n → ℝ → ℝ)
    (hy : IsCentersQ (n : ℝ) q H y) (c : Config n) (hy0 : ∀ i, y i 0 = size n i c)
    (hb : ∀ t ∈ Icc 0 H, ∀ i, y i t ≤ b) {j₀ : ℕ} {i₀ : Fin n} (hi₀ : size n i₀ c = j₀) :
    ∀ t ∈ Icc 0 H, DbarQ (n : ℝ) q y t ≤ y i₀ t ^ (q - 1)
      + b ^ (q - 1) * exp (b ^ (q - 1) * H / (n : ℝ) ^ (q - 1)) * upperMass c (j₀ + 1) / n := by
  intro t ht
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : ∀ i, 0 ≤ y i 0 := fun i => by rw [hy0]; exact Nat.cast_nonneg _
  have hmass0 : ∑ i, y i 0 = n := by simp_rw [hy0]; exact TwoChoices.sum_size n c
  have hmass := centersQ_mass hq hy hnR.ne' hmass0 t ht
  have hnn : ∀ i, 0 ≤ y i t := fun i => centersQ_nonneg hy i (hpos i) t ht
  set E := b ^ (q - 1) * exp (b ^ (q - 1) * H / (n : ℝ) ^ (q - 1))
  have hE0 : 0 ≤ E := by positivity
  have hpt : ∀ i, y i t ^ q ≤ y i₀ t ^ (q - 1) * y i t +
      E * (if j₀ + 1 ≤ size n i c then (size n i c : ℝ) else 0) := by
    intro i
    by_cases hi : j₀ + 1 ≤ size n i c
    · simp only [hi, ite_true]
      have hg := centersQ_growth hq hy hnR hpos hmass0 le_rfl hb i t ht
      rw [hy0] at hg
      have hexp : exp (b ^ (q - 1) * t / (n : ℝ) ^ (q - 1)) ≤ exp (b ^ (q - 1) * H / (n : ℝ) ^ (q - 1)) := by
        apply exp_le_exp.2
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by positivity)) (by positivity)
      have h1 : y i t ^ q ≤ b ^ (q - 1) * y i t := pow_le_mul hq (hnn i) (hb t ht i)
      have h2 : b ^ (q - 1) * y i t ≤ E * size n i c := by
        calc b ^ (q - 1) * y i t ≤ b ^ (q - 1) * ((size n i c : ℝ) * exp (b ^ (q - 1) * H / (n : ℝ) ^ (q - 1))) :=
              mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)))
                (by positivity)
          _ = E * size n i c := by ring
      have : 0 ≤ y i₀ t ^ (q - 1) * y i t := mul_nonneg (pow_nonneg (hnn i₀) _) (hnn i)
      linarith
    · simp only [hi, ite_false, mul_zero, add_zero]
      have hle : y i 0 ≤ y i₀ 0 := by rw [hy0, hy0, hi₀]; exact_mod_cast (by omega : size n i c ≤ j₀)
      have := centersQ_mono hy hle t ht
      exact pow_le_mul hq (hnn i) this
  have hsum : ∑ i, y i t ^ q ≤ y i₀ t ^ (q - 1) * n + E * upperMass c (j₀ + 1) := by
    calc ∑ i, y i t ^ q ≤ ∑ i, (y i₀ t ^ (q - 1) * y i t +
          E * (if j₀ + 1 ≤ size n i c then (size n i c : ℝ) else 0)) := Finset.sum_le_sum fun i _ => hpt i
      _ = y i₀ t ^ (q - 1) * ∑ i, y i t + E * upperMass c (j₀ + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, upperMass, Finset.sum_filter]
      _ = _ := by rw [hmass]
  unfold DbarQ
  rw [div_le_iff₀ hnR]
  have : (y i₀ t ^ (q - 1) + E * upperMass c (j₀ + 1) / n) * n
      = y i₀ t ^ (q - 1) * n + E * upperMass c (j₀ + 1) := by field_simp
  rw [this]
  exact hsum

/-- **The first hit of a large `q`-center at an integer time.** Let `y` be `q`-centers on `[0,H]` with
nonnegative start of mass `n`, all starting below `b - 1`, with `b^q ≤ n^{q-1}`. If some center reaches `b` by
`H`, there is an integer `1 ≤ H' ≤ H` with all centers `≤ b` on `[0,H']` and some center `≥ b - 1` at `H'`. -/
lemma firstQ_hit (hq : 1 ≤ q) {H b : ℝ} (hn : 0 < n) (y : Fin n → ℝ → ℝ) (hy : IsCentersQ (n : ℝ) q H y)
    (hpos : ∀ i, 0 ≤ y i 0) (hmass : ∑ i, y i 0 = n) (hstart : ∀ i, y i 0 < b - 1)
    (hbn : b ^ q ≤ (n : ℝ) ^ (q - 1)) (hex : ∃ t ∈ Icc 0 H, ∃ i, b ≤ y i t) :
    ∃ H' : ℕ, 1 ≤ H' ∧ (H' : ℝ) ≤ H ∧ (∀ t ∈ Icc 0 (H' : ℝ), ∀ i, y i t ≤ b) ∧ ∃ i₀, b - 1 ≤ y i₀ H' := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) < (n : ℝ) ^ (q - 1) := by positivity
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
  have hnn : ∀ t ∈ Icc 0 t₁, ∀ i, 0 ≤ y i t := fun t ht i => centersQ_nonneg hy i (hpos i) t (hsub ht)
  have hD : ∀ t ∈ Icc 0 t₁, 0 ≤ DbarQ (n : ℝ) q y t ∧ DbarQ (n : ℝ) q y t ≤ b ^ (q - 1) := fun t ht =>
    dbarQ_mem hq hnR (fun i => ⟨hnn t ht i, hbelow t ht i⟩) (centersQ_mass hq hy hnR.ne' hmass t (hsub ht))
  have hlip : ∀ i, ∀ s ∈ Icc 0 t₁, ∀ t ∈ Icc 0 t₁,
      |y i t - y i s| ≤ b ^ q / (n : ℝ) ^ (q - 1) * |t - s| := by
    intro i s hs t ht
    have := (convex_Icc (0 : ℝ) t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := y i) (f' := fun u => y i u * (y i u ^ (q - 1) - DbarQ (n : ℝ) q y u) / (n : ℝ) ^ (q - 1))
      (C := b ^ q / (n : ℝ) ^ (q - 1))
      (fun u hu => (hy i u (hsub hu)).mono hsub) (fun u hu => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hN]
        apply div_le_div_of_nonneg_right _ hN.le
        rw [abs_mul]
        have h1 := hnn u hu i; have h2 := hbelow u hu i; have h3 := hD u hu
        have hp0 : 0 ≤ y i u ^ (q - 1) := pow_nonneg h1 _
        have hp1 : y i u ^ (q - 1) ≤ b ^ (q - 1) := pow_le_pow_left₀ h1 h2 _
        have : |y i u ^ (q - 1) - DbarQ (n : ℝ) q y u| ≤ b ^ (q - 1) := abs_le.2 ⟨by linarith, by linarith⟩
        rw [abs_of_nonneg h1]
        calc y i u * |y i u ^ (q - 1) - DbarQ (n : ℝ) q y u| ≤ b * b ^ (q - 1) :=
              mul_le_mul h2 this (abs_nonneg _) (by linarith)
          _ = b ^ q := by rw [← pow_succ', Nat.sub_add_cancel hq]) hs ht
    simpa [Real.norm_eq_abs] using this
  have hq' : b ^ q / (n : ℝ) ^ (q - 1) ≤ 1 := (div_le_one hN).2 hbn
  have hq0 : 0 ≤ b ^ q / (n : ℝ) ^ (q - 1) := by positivity
  have ht₁0 : 0 ≤ t₁ := ht₁H.1
  have hmem0 : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht₁0⟩
  have hmem1 : t₁ ∈ Icc 0 t₁ := ⟨ht₁0, le_rfl⟩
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
  have h3 : y i₁ t₁ - y i₁ ⌊t₁⌋₊ ≤ 1 :=
    (le_abs_self _).trans (h.trans (by nlinarith [abs_nonneg (t₁ - ⌊t₁⌋₊)]))
  linarith [hi₁']

variable [NeZero n] [NeZero q]

/-- The avoidance probabilities only use the schedule at times `≤ H`. -/
lemma avoidQ_congr {J H : ℕ} {d d' : ℕ → ℝ} (h : ∀ t ≤ H, d t = d' t) (k : ℕ) :
    avoidQ (n := n) (q := q) J H d k = avoidQ (n := n) (q := q) J H d' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext j
    simp only [avoidQ, ih, h (H - (k + 1)) (Nat.sub_le _ _)]

lemma qcoll_le_of_lt {c : Config n} {J : ℕ} (hq : 1 ≤ q) (hc : ∀ i, size n i c < J) :
    qcoll n q c ≤ (J : ℝ) ^ (q - 1) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  unfold qcoll
  rw [div_le_iff₀ hn]
  calc ∑ k, (size n k c : ℝ) ^ q ≤ ∑ k, (J : ℝ) ^ (q - 1) * size n k c :=
        Finset.sum_le_sum fun k _ => pow_le_mul hq (Nat.cast_nonneg _) (by exact_mod_cast (hc k).le)
    _ = (J : ℝ) ^ (q - 1) * n := by rw [← Finset.mul_sum, TwoChoices.sum_size]

set_option maxHeartbeats 2000000 in
/-- **The branch "many trials", at one `n`, power `q`.** All groups start below `V log n`; `y` are `q`-centers on
`[0,H]` from the initial sizes, at most `3V log n` there; `V log n ≤ J ≤ 2V log n + 1`. Assume the conclusion `hT`
of Lemma `lem:tilt` (with `C₁ = (3V)^{q-1}e^{(3V)^{q-1}U}` and schedule `D̄_t + w`) and of tracking `hTr` with
window `w ≥ 1`. Then `ℙ(T_J > H) ≤ 1/n + E_tr`. -/
theorem trials_at_q (hq : 2 ≤ q) {V U ρ Etr w : ℝ} (hV : 1 ≤ V) (c₀ : Config n)
    (hℓ : 1 ≤ log n) (hsmall : ∀ i, (size n i c₀ : ℝ) < V * log n) {H J : ℕ}
    (hH : (H : ℝ) ≤ U * ((n : ℝ) / log n) ^ (q - 1)) (hJ1 : V * log n ≤ J) (hJ2 : (J : ℝ) ≤ 2 * V * log n + 1)
    (y : Fin n → ℝ → ℝ) (hy : IsCentersQ (n : ℝ) q H y) (hy0 : ∀ i, y i 0 = size n i c₀)
    (hb : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, y i t ≤ 3 * V * log n) (hw : 1 ≤ w)
    (hT : ∀ (i₀ : Fin n) (j₀ : ℕ), y i₀ 0 = j₀ → 1 ≤ j₀ → j₀ < J →
      (∀ t : ℕ, t ≤ H → DbarQ (n : ℝ) q y t
          ≤ y i₀ t ^ (q - 1) + (3 * V) ^ (q - 1) * exp ((3 * V) ^ (q - 1) * U) * log n ^ (q - 2)) →
      (n : ℝ) ^ (-ρ) ≤ 1 - avoidQ (n := n) (q := q) J H (fun t => DbarQ (n : ℝ) q y t + w) H j₀)
    (hTr : (chain n q c₀).real {ω | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < ⌈(3 * V + 1 + 1) * log n⌉₊) ∧
          w < |qcoll n q (ω t) - DbarQ (n : ℝ) q y t|} ≤ Etr)
    (hn1 : (3 * V * log n) ^ (q - 1) + w ≤ (n : ℝ) ^ (q - 1)) (hn2 : (2 * V * log n + 1) ^ q ≤ n)
    (hn3 : V * log n ^ 3 ≤ (n : ℝ) * (n : ℝ) ^ (-ρ)) :
    (chain n q c₀).real {ω | ∀ t ≤ H, ∀ i, size n i (ω t) < J} ≤ 1 / n + Etr := by
  set ℓ := log (n : ℝ)
  have hq1 : 1 ≤ q := by omega
  have hnpos : 0 < n := Nat.pos_of_neZero n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hℓ0 : 0 < ℓ := by linarith
  have hb0 : (0 : ℝ) ≤ 3 * V * ℓ := by positivity
  have hpos : ∀ i, 0 ≤ y i 0 := fun i => by rw [hy0]; exact Nat.cast_nonneg _
  have hmass0 : ∑ i, y i 0 = n := by simp_rw [hy0]; exact TwoChoices.sum_size n c₀
  obtain ⟨hj1, hjmass, hjnext, i₀, hi₀⟩ := quantile_spec c₀ hnpos hℓ
  set j₀ := quantile c₀
  have hD := dbarQ_le_trials hq1 hnpos hb0 y hy c₀ hy0 hb hi₀
  have hC₁ : ∀ t : ℕ, t ≤ H → DbarQ (n : ℝ) q y t
      ≤ y i₀ t ^ (q - 1) + (3 * V) ^ (q - 1) * exp ((3 * V) ^ (q - 1) * U) * ℓ ^ (q - 2) := by
    intro t ht
    have htm : (t : ℝ) ∈ Icc (0 : ℝ) H := ⟨Nat.cast_nonneg _, by exact_mod_cast ht⟩
    refine (hD t htm).trans (add_le_add (le_refl _) ?_)
    have hN : (0 : ℝ) < (n : ℝ) ^ (q - 1) := by positivity
    have hpowℓ : (3 * V * ℓ) ^ (q - 1) = (3 * V) ^ (q - 1) * ℓ ^ (q - 1) := mul_pow _ _ _
    have hexp : exp ((3 * V * ℓ) ^ (q - 1) * H / (n : ℝ) ^ (q - 1)) ≤ exp ((3 * V) ^ (q - 1) * U) := by
      apply exp_le_exp.2
      rw [div_le_iff₀ hN, hpowℓ]
      have e : U * ((n : ℝ) / ℓ) ^ (q - 1) * ℓ ^ (q - 1) = U * (n : ℝ) ^ (q - 1) := by
        rw [div_pow]; field_simp
      have h1 : (H : ℝ) * ℓ ^ (q - 1) ≤ U * (n : ℝ) ^ (q - 1) := by
        rw [← e]; exact mul_le_mul_of_nonneg_right hH (by positivity)
      have : 0 ≤ (3 * V) ^ (q - 1) := by positivity
      nlinarith
    have hm := upperMass_nonneg c₀ (j₀ + 1)
    have hℓq : ℓ ^ (q - 1) = ℓ ^ (q - 2) * ℓ := by
      rw [← pow_succ]; congr 1; omega
    calc (3 * V * ℓ) ^ (q - 1) * exp ((3 * V * ℓ) ^ (q - 1) * H / (n : ℝ) ^ (q - 1)) * upperMass c₀ (j₀ + 1) / n
        ≤ (3 * V * ℓ) ^ (q - 1) * exp ((3 * V) ^ (q - 1) * U) * (n / ℓ) / n := by gcongr
      _ = (3 * V) ^ (q - 1) * exp ((3 * V) ^ (q - 1) * U) * ℓ ^ (q - 2) := by
          rw [hpowℓ, hℓq]; field_simp
  have hj₀J : j₀ < J := by
    have h1 : (j₀ : ℝ) < V * ℓ := by rw [← hi₀]; exact hsmall i₀
    exact_mod_cast h1.trans_le hJ1
  have htilt := hT i₀ j₀ (by rw [hy0]; exact_mod_cast hi₀) hj1 hj₀J hC₁
  set d' : ℕ → ℝ := fun t => DbarQ (n : ℝ) q y (min t H : ℕ) + w
  have hagree : ∀ t ≤ H, (fun t : ℕ => DbarQ (n : ℝ) q y t + w) t = d' t := by
    intro t ht; simp only [d', min_eq_left ht]
  rw [avoidQ_congr hagree] at htilt
  have hDb : ∀ t : ℕ, 0 ≤ DbarQ (n : ℝ) q y (min t H : ℕ) ∧
      DbarQ (n : ℝ) q y (min t H : ℕ) ≤ (3 * V * ℓ) ^ (q - 1) := by
    intro t
    have htm : ((min t H : ℕ) : ℝ) ∈ Icc (0 : ℝ) H := ⟨Nat.cast_nonneg _, by exact_mod_cast min_le_right t H⟩
    exact dbarQ_mem hq1 hnR (fun i => ⟨centersQ_nonneg hy i (hpos i) _ htm, hb _ htm i⟩)
      (centersQ_mass hq1 hy hnR.ne' hmass0 _ htm)
  have hJ1' : (1 : ℝ) ≤ J := le_trans (by nlinarith) hJ1
  have hJq : (J : ℝ) ^ q ≤ n := (pow_le_pow_left₀ (by linarith) hJ2 q).trans hn2
  have hJn : (J : ℝ) ≤ n := by
    have : (J : ℝ) ≤ (J : ℝ) ^ q := le_self_pow₀ hJ1' (by omega)
    linarith
  have hA : ∀ t, AdmissibleQ n q J (d' t) := by
    intro t
    obtain ⟨h0, h1⟩ := hDb t
    refine ⟨?_, ?_, by exact_mod_cast hJn⟩
    · show DbarQ (n : ℝ) q y (min t H : ℕ) + w ≤ (n : ℝ) ^ (q - 1)
      linarith
    · have hd1 : 1 ≤ d' t := by show 1 ≤ DbarQ (n : ℝ) q y (min t H : ℕ) + w; linarith
      have h1 : ((J : ℝ) - 1) ^ q ≤ (J : ℝ) ^ q := pow_le_pow_left₀ (by linarith) (by linarith) q
      have : (n : ℝ) ≤ n * d' t := le_mul_of_one_le_right hnR.le hd1
      linarith
  set I := Finset.univ.filter (fun i => j₀ ≤ size n i c₀)
  have hWit := witness_exp_q (H := H) c₀ hA I (fun _ => j₀) (fun i hi => (Finset.mem_filter.1 hi).2)
  have hcard : (n : ℝ) / ℓ ≤ I.card * (V * ℓ) :=
    hjmass.trans (card_ge c₀ j₀ fun i => (hsmall i).le)
  have hsum : I.card * (n : ℝ) ^ (-ρ) ≤ ∑ i ∈ I, (1 - hWQ (n := n) (q := q) J H d' 0 j₀) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [hWQ] using htilt) (Nat.cast_nonneg _)
  have hexp : exp (-∑ i ∈ I, (1 - hWQ (n := n) (q := q) J H d' 0 j₀)) ≤ 1 / n := by
    rw [one_div, ← exp_log hnR, ← exp_neg]
    apply exp_le_exp.2
    have hpow : 0 < (n : ℝ) ^ (-ρ) := rpow_pos_of_pos hnR _
    have h1 : (n : ℝ) * (n : ℝ) ^ (-ρ) ≤ I.card * (V * ℓ) * ℓ * (n : ℝ) ^ (-ρ) := by
      have : (n : ℝ) ≤ I.card * (V * ℓ) * ℓ := by
        rw [div_le_iff₀ hℓ0] at hcard; linarith
      exact mul_le_mul_of_nonneg_right this hpow.le
    have h2 : V * ℓ ^ 3 ≤ I.card * (n : ℝ) ^ (-ρ) * (V * ℓ ^ 2) := by nlinarith
    have h3 : ℓ ≤ I.card * (n : ℝ) ^ (-ρ) := by
      have hV2 : 0 < V * ℓ ^ 2 := by positivity
      by_contra hlt
      push Not at hlt
      have : I.card * (n : ℝ) ^ (-ρ) * (V * ℓ ^ 2) < ℓ * (V * ℓ ^ 2) := mul_lt_mul_of_pos_right hlt hV2
      nlinarith
    linarith
  have hJJ' : J ≤ ⌈(3 * V + 1 + 1) * ℓ⌉₊ := by
    have : (J : ℝ) ≤ (3 * V + 1 + 1) * ℓ := by nlinarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hsub : {ω : ℕ → Config n | ∀ t ≤ H, ∀ i, size n i (ω t) < J} ⊆
      {ω | ∀ t ≤ H, (∀ i, size n i (ω t) < J) ∧ qcoll n q (ω t) ≤ d' t} ∪
      {ω | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < ⌈(3 * V + 1 + 1) * ℓ⌉₊) ∧
          w < |qcoll n q (ω t) - DbarQ (n : ℝ) q y t|} := by
    intro ω hω
    by_cases hgood : ∀ t ≤ H, (∀ i, size n i (ω t) < J) ∧ qcoll n q (ω t) ≤ d' t
    · exact Or.inl hgood
    · right
      push Not at hgood
      obtain ⟨t, ht, hbad⟩ := hgood
      have hcol := hbad (hω t ht)
      simp only [d', min_eq_left ht] at hcol
      refine ⟨t, ht, fun s hs i => (hω s (hs.trans ht) i).trans_le hJJ', ?_⟩
      rw [lt_abs]; left; linarith
  calc (chain n q c₀).real {ω | ∀ t ≤ H, ∀ i, size n i (ω t) < J}
      ≤ (chain n q c₀).real ({ω | ∀ t ≤ H, (∀ i, size n i (ω t) < J) ∧ qcoll n q (ω t) ≤ d' t} ∪
          {ω | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < ⌈(3 * V + 1 + 1) * ℓ⌉₊) ∧
            w < |qcoll n q (ω t) - DbarQ (n : ℝ) q y t|}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 1 / n + Etr := add_le_add (hWit.trans hexp) hTr

end ReportFacts.QSample

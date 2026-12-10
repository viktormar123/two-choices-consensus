import ReportFacts.Centers

/-!
# The centers of the `q`-sample chain

Functions `y_i` on `[0,H]` are `q`-centers if `y_i' = y_i·(y_i^{q-1} - D̄)/n^{q-1}` with `D̄ = n⁻¹∑_i y_i^q`
(`IsCentersQ`). This is the power-`q` version of `ReportFacts.Centers`; the proofs are the same Grönwall and
intermediate-value arguments.

* `centersQ_nonneg`: nonnegativity is preserved;
* `centersQ_mono`: the order is preserved, since `y_j^q - y_i^q = (y_j - y_i)·∑_a y_j^a y_i^{q-1-a}`;
* `centersQ_mass`: the total mass satisfies `Σ' = D̄·(n - Σ)/n^{q-1}`, so mass `n` is preserved;
* `centersQ_growth`: while all centers are at most `b`, `y_i(t) ≤ y_i(0)·e^{b^{q-1}t/n^{q-1}}`;
* `centersQ_step`: one round of the centers is one Euler step up to `(3q+1)·b^{2q-1}/n^{2(q-1)}`.

Existence is proved in `CentersQExist.lean`.
-/

open Set Real

namespace ReportFacts.CentersQ

open ReportFacts.Centers (zero_of_linear nonneg_of_linear bounded_on)

variable {ι : Type*} [Fintype ι]

/-- `D̄ = n⁻¹∑_i y_i^q`. -/
noncomputable def DbarQ (n : ℝ) (q : ℕ) (y : ι → ℝ → ℝ) (t : ℝ) : ℝ := (∑ i, y i t ^ q) / n

/-- The `q`-center equations `y_i' = y_i·(y_i^{q-1} - D̄)/n^{q-1}` on `[0,H]`. -/
def IsCentersQ (n : ℝ) (q : ℕ) (H : ℝ) (y : ι → ℝ → ℝ) : Prop :=
  ∀ i, ∀ t ∈ Icc 0 H,
    HasDerivWithinAt (y i) (y i t * (y i t ^ (q - 1) - DbarQ n q y t) / n ^ (q - 1)) (Icc 0 H) t

variable {n H : ℝ} {q : ℕ} {y : ι → ℝ → ℝ}

lemma IsCentersQ.continuousOn (hy : IsCentersQ n q H y) (i : ι) : ContinuousOn (y i) (Icc 0 H) :=
  fun t ht => (hy i t ht).continuousWithinAt

lemma IsCentersQ.dbar_continuousOn (hy : IsCentersQ n q H y) : ContinuousOn (DbarQ n q y) (Icc 0 H) :=
  (continuousOn_finsetSum _ fun i _ => (hy.continuousOn i).pow q).div_const _

lemma IsCentersQ.right (hy : IsCentersQ n q H y) (i : ι) {t : ℝ} (ht : t ∈ Ico 0 H) :
    HasDerivWithinAt (y i) (y i t * (y i t ^ (q - 1) - DbarQ n q y t) / n ^ (q - 1)) (Ici t) t :=
  (hy i t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

lemma IsCentersQ.mono_horizon (hy : IsCentersQ n q H y) {H' : ℝ} (h : H' ≤ H) : IsCentersQ n q H' y :=
  fun i t ht => (hy i t ⟨ht.1, ht.2.trans h⟩).mono (Icc_subset_Icc_right h)

/-- **`q`-centers stay nonnegative.** -/
theorem centersQ_nonneg (hy : IsCentersQ n q H y) (i : ι) (h0 : 0 ≤ y i 0) :
    ∀ t ∈ Icc 0 H, 0 ≤ y i t := by
  obtain ⟨K, hK⟩ := bounded_on (g := fun t => (y i t ^ (q - 1) - DbarQ n q y t) / n ^ (q - 1))
    ((((hy.continuousOn i).pow (q - 1)).sub hy.dbar_continuousOn).div_const _)
  exact nonneg_of_linear (hy.continuousOn i)
    (fun t ht => by simpa only [mul_div_assoc] using hy.right i ht) hK h0

/-- **`q`-centers keep their initial order.** -/
theorem centersQ_mono (hy : IsCentersQ n q H y) {i j : ι} (h0 : y i 0 ≤ y j 0) :
    ∀ t ∈ Icc 0 H, y i t ≤ y j t := by
  set m := q - 1
  set P : ℝ → ℝ := fun t => ∑ a ∈ Finset.range (m + 1), y j t ^ a * y i t ^ (m + 1 - 1 - a)
  have hP : ContinuousOn P (Icc 0 H) :=
    continuousOn_finsetSum _ fun a _ => ((hy.continuousOn j).pow a).mul ((hy.continuousOn i).pow _)
  obtain ⟨K, hK⟩ := bounded_on (g := fun t => (P t - DbarQ n q y t) / n ^ m)
    ((hP.sub hy.dbar_continuousOn).div_const _)
  have h := nonneg_of_linear (z := fun t => y j t - y i t) ((hy.continuousOn j).sub (hy.continuousOn i))
    (fun t ht => by
      convert (hy.right j ht).sub (hy.right i ht) using 1
      have hg := geom_sum₂_mul (y j t) (y i t) (m + 1)
      have key : y j t * (y j t ^ m - DbarQ n q y t) - y i t * (y i t ^ m - DbarQ n q y t)
          = (y j t - y i t) * (P t - DbarQ n q y t) := by
        simp only [P]
        rw [pow_succ, pow_succ] at hg
        linear_combination -hg
      rw [← sub_div, key, mul_div_assoc]) hK (by simpa using h0)
  exact fun t ht => sub_nonneg.1 (h t ht)

/-- **`q`-centers keep their mass.** If `q ≥ 1`, `n ≠ 0` and `∑_i y_i(0) = n`, then `∑_i y_i(t) = n`. -/
theorem centersQ_mass (hq : 1 ≤ q) (hy : IsCentersQ n q H y) (hn : n ≠ 0) (h0 : ∑ i, y i 0 = n) :
    ∀ t ∈ Icc 0 H, ∑ i, y i t = n := by
  obtain ⟨K, hK⟩ := bounded_on (g := fun t => -(DbarQ n q y t / n ^ (q - 1)))
    (hy.dbar_continuousOn.div_const _).neg
  have hc : ContinuousOn (fun t => ∑ i, y i t - n) (Icc 0 H) :=
    (continuousOn_finsetSum _ fun i _ => hy.continuousOn i).sub continuousOn_const
  have h := zero_of_linear (z := fun t => ∑ i, y i t - n) (g := fun t => -(DbarQ n q y t / n ^ (q - 1))) hc
    (fun t ht => by
      have hs := (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => hy.right i ht).sub_const n
      convert hs using 1
      have hDdef : DbarQ n q y t * n = ∑ i, y i t ^ q := by rw [DbarQ]; field_simp
      have hpow : ∀ i, y i t * y i t ^ (q - 1) = y i t ^ q := fun i => by
        rw [← pow_succ', Nat.sub_add_cancel hq]
      have hsum : ∑ i, y i t * (y i t ^ (q - 1) - DbarQ n q y t) / n ^ (q - 1)
          = ((∑ i, y i t ^ q) - DbarQ n q y t * ∑ i, y i t) / n ^ (q - 1) := by
        rw [← Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => by rw [← hpow i]; ring
      rw [hsum, ← hDdef]
      ring) hK (by simp [h0])
  exact fun t ht => sub_eq_zero.1 (h t ht)

/-- `y^q ≤ b^{q-1}·y` for `0 ≤ y ≤ b` and `q ≥ 1`. -/
lemma pow_le_mul {a b : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hab : a ≤ b) : a ^ q ≤ b ^ (q - 1) * a := by
  rw [← Nat.sub_add_cancel hq, pow_succ, Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab _) ha

/-- If all coordinates are in `[0,b]` with mass `n > 0`, then `0 ≤ D̄ ≤ b^{q-1}`. -/
lemma dbarQ_mem (hq : 1 ≤ q) (hn : 0 < n) {t b : ℝ} (hb : ∀ j, 0 ≤ y j t ∧ y j t ≤ b)
    (hm : ∑ j, y j t = n) : 0 ≤ DbarQ n q y t ∧ DbarQ n q y t ≤ b ^ (q - 1) := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => pow_nonneg (hb j).1 _) hn.le, ?_⟩
  rw [DbarQ, div_le_iff₀ hn]
  calc ∑ j, y j t ^ q ≤ ∑ j, b ^ (q - 1) * y j t :=
        Finset.sum_le_sum fun j _ => pow_le_mul hq (hb j).1 (hb j).2
    _ = b ^ (q - 1) * n := by rw [← Finset.mul_sum, hm]

/-- **Growth bound.** For `q`-centers of mass `n > 0` with nonnegative starts, on an initial interval `[0,T]`
where all centers are at most `b`, `y_i(t) ≤ y_i(0)·e^{b^{q-1}t/n^{q-1}}`. -/
theorem centersQ_growth (hq : 1 ≤ q) (hy : IsCentersQ n q H y) (hn : 0 < n) (hpos : ∀ i, 0 ≤ y i 0)
    (hmass : ∑ i, y i 0 = n) {T b : ℝ} (hT : T ≤ H) (hb : ∀ t ∈ Icc 0 T, ∀ i, y i t ≤ b) (i : ι) :
    ∀ t ∈ Icc 0 T, y i t ≤ y i 0 * exp (b ^ (q - 1) * t / n ^ (q - 1)) := by
  have hsub : Icc 0 T ⊆ Icc 0 H := Icc_subset_Icc_right hT
  have hnn : ∀ t ∈ Icc 0 T, ∀ j, 0 ≤ y j t := fun t ht j => centersQ_nonneg hy j (hpos j) t (hsub ht)
  have hD : ∀ t ∈ Icc 0 T, 0 ≤ DbarQ n q y t ∧ DbarQ n q y t ≤ b ^ (q - 1) := fun t ht =>
    dbarQ_mem hq hn (fun j => ⟨hnn t ht j, hb t ht j⟩) (centersQ_mass hq hy hn.ne' hmass t (hsub ht))
  have hN : 0 < n ^ (q - 1) := pow_pos hn _
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (ε := 0) (δ := |y i 0|)
    (K := b ^ (q - 1) / n ^ (q - 1))
    ((hy.continuousOn i).mono hsub)
    (fun s hs => (hy.right i ⟨hs.1, hs.2.trans_le hT⟩).mono (Ici_subset_Ici.2 le_rfl)) le_rfl
    (fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      have h1 := hnn s hs' i
      have h2 := hb s hs' i
      obtain ⟨hD0, hD1⟩ := hD s hs'
      have h3 : 0 ≤ y i s ^ (q - 1) := pow_nonneg h1 _
      have h4 : y i s ^ (q - 1) ≤ b ^ (q - 1) := pow_le_pow_left₀ h1 h2 _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_zero, abs_of_nonneg h1, abs_div, abs_mul,
        abs_of_nonneg h1, abs_of_pos hN, div_mul_eq_mul_div, mul_comm (b ^ (q - 1)) (y i s)]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h1) hN.le
      rw [abs_le]; constructor <;> linarith) t ht
  rw [gronwallBound_ε0, Real.norm_eq_abs, abs_of_nonneg (hpos i), sub_zero] at h
  rw [abs_of_nonneg (hnn t ht i)] at h
  calc y i t ≤ y i 0 * exp (b ^ (q - 1) / n ^ (q - 1) * t) := h
    _ = y i 0 * exp (b ^ (q - 1) * t / n ^ (q - 1)) := by ring_nf

/-- `|a^q - c^q| ≤ q·b^{q-1}·|a - c|` and `|a^q - c^q| ≤ q·b^{q-2}·(a + c)·|a - c|` on `[0,b]`, `q ≥ 2`. -/
lemma abs_pow_sub_pow_le' (hq : 2 ≤ q) {a c b : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcb : c ≤ b) :
    |a ^ q - c ^ q| ≤ q * b ^ (q - 1) * |a - c| ∧
      |a ^ q - c ^ q| ≤ q * b ^ (q - 2) * (a + c) * |a - c| := by
  have h := abs_pow_sub_pow_le (a := a) (b := c) (n := q)
  rw [abs_of_nonneg ha, abs_of_nonneg hc] at h
  set M := max a c
  have hM0 : 0 ≤ M := le_max_of_le_left ha
  have hMb : M ≤ b := max_le hab hcb
  have hMac : M ≤ a + c := max_le (by linarith) (by linarith)
  have e : q - 1 = q - 2 + 1 := by omega
  have h1 : M ^ (q - 1) ≤ b ^ (q - 1) := pow_le_pow_left₀ hM0 hMb _
  have h2 : M ^ (q - 1) ≤ b ^ (q - 2) * (a + c) := by
    rw [e, pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hM0 hMb _) hMac hM0 (pow_nonneg (hM0.trans hMb) _)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  constructor
  · calc |a ^ q - c ^ q| ≤ |a - c| * q * M ^ (q - 1) := h
      _ ≤ |a - c| * q * b ^ (q - 1) := by gcongr
      _ = _ := by ring
  · calc |a ^ q - c ^ q| ≤ |a - c| * q * M ^ (q - 1) := h
      _ ≤ |a - c| * q * (b ^ (q - 2) * (a + c)) := by gcongr
      _ = _ := by ring

/-- **One round of the `q`-centers.** Let `q ≥ 2` and `N = n^{q-1}`. If on `[t, t+1] ⊆ [0,H]` all centers lie in
`[0,b]` and have mass `n > 0`, then `|y_i(t+1) - y_i(t) - y_i(t)·(y_i(t)^{q-1} - D̄_t)/N| ≤ (3q+1)·b^{2q-1}/N²`. -/
theorem centersQ_step (hq : 2 ≤ q) (hy : IsCentersQ n q H y) (hn : 0 < n) {t b : ℝ} (ht0 : 0 ≤ t)
    (htH : t + 1 ≤ H) (hb : ∀ s ∈ Icc t (t + 1), ∀ j, 0 ≤ y j s ∧ y j s ≤ b)
    (hmass : ∀ s ∈ Icc t (t + 1), ∑ j, y j s = n) (i : ι) :
    |y i (t + 1) - y i t - y i t * (y i t ^ (q - 1) - DbarQ n q y t) / n ^ (q - 1)|
      ≤ (3 * q + 1) * b ^ (2 * q - 1) / (n ^ (q - 1)) ^ 2 := by
  have hq1 : 1 ≤ q := by omega
  set N := n ^ (q - 1) with hNdef
  have hN : 0 < N := pow_pos hn _
  have hsub : Icc t (t + 1) ⊆ Icc 0 H := Icc_subset_Icc ht0 htH
  have htt : t ∈ Icc t (t + 1) := ⟨le_rfl, by linarith⟩
  have hb0 : 0 ≤ b := (hb t htt i).1.trans (hb t htt i).2
  have hD : ∀ s ∈ Icc t (t + 1), 0 ≤ DbarQ n q y s ∧ DbarQ n q y s ≤ b ^ (q - 1) := fun s hs =>
    dbarQ_mem hq1 hn (hb s hs) (hmass s hs)
  have hbq : b * b ^ (q - 1) = b ^ q := by rw [← pow_succ', Nat.sub_add_cancel hq1]
  have hright : ∀ j, ∀ s ∈ Ico t (t + 1),
      HasDerivWithinAt (y j) (y j s * (y j s ^ (q - 1) - DbarQ n q y s) / N) (Ici s) s := fun j s hs =>
    hy.right j ⟨ht0.trans hs.1, hs.2.trans_le htH⟩
  have hgap : ∀ j, ∀ s ∈ Icc t (t + 1), |y j s ^ (q - 1) - DbarQ n q y s| ≤ b ^ (q - 1) := by
    intro j s hs
    obtain ⟨h1, h2⟩ := hb s hs j
    obtain ⟨h3, h4⟩ := hD s hs
    have : 0 ≤ y j s ^ (q - 1) := pow_nonneg h1 _
    have : y j s ^ (q - 1) ≤ b ^ (q - 1) := pow_le_pow_left₀ h1 h2 _
    rw [abs_le]; constructor <;> linarith
  -- Each center moves at speed at most `b^q/N`.
  have hmove : ∀ j, ∀ s ∈ Icc t (t + 1), |y j s - y j t| ≤ b ^ q / N * (s - t) := by
    intro j
    have := norm_image_sub_le_of_norm_deriv_right_le_segment ((hy.continuousOn j).mono hsub)
      (hright j) (C := b ^ q / N) (fun s hs => by
        have hs' := Ico_subset_Icc_self hs
        obtain ⟨h1, h2⟩ := hb s hs' j
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hN, abs_mul, abs_of_nonneg h1]
        refine div_le_div_of_nonneg_right ?_ hN.le
        rw [← hbq]
        exact mul_le_mul h2 (hgap j s hs') (abs_nonneg _) hb0)
    simpa [Real.norm_eq_abs] using this
  -- `D̄` moves at speed at most `2q·b^{2q-2}/N`.
  have hDmove : ∀ s ∈ Icc t (t + 1),
      |DbarQ n q y s - DbarQ n q y t| ≤ 2 * q * b ^ (2 * q - 2) / N * (s - t) := by
    intro s hs
    have hst : 0 ≤ s - t := by linarith [hs.1]
    rw [DbarQ, DbarQ, ← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn, ← Finset.sum_sub_distrib]
    have e : b ^ (q - 2) * b ^ q = b ^ (2 * q - 2) := by rw [← pow_add]; congr 1; omega
    calc |∑ j, (y j s ^ q - y j t ^ q)| ≤ ∑ j, |y j s ^ q - y j t ^ q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, q * b ^ (q - 2) * (y j s + y j t) * (b ^ q / N * (s - t)) :=
          Finset.sum_le_sum fun j _ => by
            obtain ⟨a1, a2⟩ := hb s hs j
            obtain ⟨c1, c2⟩ := hb t htt j
            refine (abs_pow_sub_pow_le' hq a1 c1 a2 c2).2.trans ?_
            exact mul_le_mul_of_nonneg_left (hmove j s hs) (by positivity)
      _ = q * b ^ (q - 2) * (b ^ q / N * (s - t)) * (∑ j, y j s + ∑ j, y j t) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = 2 * q * b ^ (2 * q - 2) / N * (s - t) * n := by
          rw [hmass s hs, hmass t htt, ← e]; ring
  -- The remainder.
  set F : ℝ → ℝ := fun s => y i s * (y i s ^ (q - 1) - DbarQ n q y s) / N
  set g : ℝ → ℝ := fun s => y i s - y i t - (s - t) * F t
  have hg := norm_image_sub_le_of_norm_deriv_right_le_segment (f := g)
    (f' := fun s => F s - F t) (C := (3 * q + 1) * b ^ (2 * q - 1) / N ^ 2)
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
      have hm' : |y i s - y i t| ≤ b ^ q / N := (hmove i s hs').trans (by
        have : 0 ≤ b ^ q / N := by positivity
        nlinarith)
      have hdm' : |DbarQ n q y s - DbarQ n q y t| ≤ 2 * q * b ^ (2 * q - 2) / N := (hDmove s hs').trans (by
        have : 0 ≤ 2 * q * b ^ (2 * q - 2) / N := by positivity
        nlinarith)
      have hpq : y i s * y i s ^ (q - 1) = y i s ^ q := by rw [← pow_succ', Nat.sub_add_cancel hq1]
      have hpq' : y i t * y i t ^ (q - 1) = y i t ^ q := by rw [← pow_succ', Nat.sub_add_cancel hq1]
      rw [Real.norm_eq_abs]
      simp only [F]
      rw [← sub_div, abs_div, abs_of_pos hN, div_le_iff₀ hN]
      have hsplit : y i s * (y i s ^ (q - 1) - DbarQ n q y s) - y i t * (y i t ^ (q - 1) - DbarQ n q y t)
          = (y i s ^ q - y i t ^ q) - (y i s - y i t) * DbarQ n q y s
            - y i t * (DbarQ n q y s - DbarQ n q y t) := by
        rw [mul_sub, mul_sub, hpq, hpq']; ring
      rw [hsplit]
      have e1 : |y i s ^ q - y i t ^ q| ≤ q * b ^ (q - 1) * (b ^ q / N) :=
        (abs_pow_sub_pow_le' hq a1 c1 a2 c2).1.trans (mul_le_mul_of_nonneg_left hm' (by positivity))
      have e2 : |(y i s - y i t) * DbarQ n q y s| ≤ b ^ q / N * b ^ (q - 1) := by
        rw [abs_mul, abs_of_nonneg d1]
        exact mul_le_mul hm' d2 d1 (by positivity)
      have e3 : |y i t * (DbarQ n q y s - DbarQ n q y t)| ≤ b * (2 * q * b ^ (2 * q - 2) / N) := by
        rw [abs_mul, abs_of_nonneg c1]
        exact mul_le_mul c2 hdm' (abs_nonneg _) hb0
      have ee1 : b ^ (q - 1) * b ^ q = b ^ (2 * q - 1) := by rw [← pow_add]; congr 1; omega
      have ee2 : b * b ^ (2 * q - 2) = b ^ (2 * q - 1) := by rw [← pow_succ']; congr 1; omega
      calc |y i s ^ q - y i t ^ q - (y i s - y i t) * DbarQ n q y s - y i t * (DbarQ n q y s - DbarQ n q y t)|
          ≤ |y i s ^ q - y i t ^ q| + |(y i s - y i t) * DbarQ n q y s|
            + |y i t * (DbarQ n q y s - DbarQ n q y t)| := (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ ≤ q * b ^ (q - 1) * (b ^ q / N) + b ^ q / N * b ^ (q - 1)
            + b * (2 * q * b ^ (2 * q - 2) / N) := by linarith
        _ = (3 * q + 1) * b ^ (2 * q - 1) / N ^ 2 * N := by
            rw [show b * (2 * q * b ^ (2 * q - 2) / N) = 2 * q * (b * b ^ (2 * q - 2)) / N by ring,
              ee2, ← ee1]
            field_simp; ring)
    (t + 1) ⟨by linarith, le_rfl⟩
  simp only [g, Real.norm_eq_abs, sub_self, sub_zero, zero_mul] at hg
  simpa [F, show t + 1 - t = 1 by ring] using hg

end ReportFacts.CentersQ

import ReportFacts.Collision
import ReportFacts.EfronStein

/-!
# One round of the energy (proof of Lemma `lem:energy`, Appendix)

For a configuration `c` with counts `x_k = N_k`, and a target vector `z` (the centers one round later):

* `integral_size_update`: `𝔼[N_k'] = m_k := ∑_v p_{v,k}`, and `lp_sum_agents` gives `m_k = x_k + f_k(x)/n`;
* `integral_sq_dist`: `𝔼∑_k (N_k' - z_k)² = ∑_k (m_k - z_k)² + ∑_v (1 - ∑_k p_{v,k}²) ≤ ∑_k (m_k - z_k)² + 2D`;
* `clipE_le_energy`: clipping the counts at `B ≥ z_k` decreases the distance;
* `variance_clipE`: the clipped energy `Ψ̃' = n⁻¹∑_k (min(N_k', B) - z_k)²` has variance at most `(4B/n)²·D`.
  Changing one updater's output changes at most two clipped counts by one, so `Ψ̃'` by at most `4B/n`, and the
  output differs from the old label with probability at most `D/n` (Efron–Stein, `efron_stein`).
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts.TwoChoices

variable (n : ℕ) [NeZero n]

/-- The integral of a function of one agent's pair. -/
lemma integral_one_agent (v : Fin n) (g : Fin n × Fin n → ℝ) :
    ∫ σ, g (σ v) ∂(sampleLaw n) = ∫ p, g p ∂(pairLaw n) := by
  classical
  set f : Fin n → Fin n × Fin n → ℝ := fun i => if i = v then g else fun _ => 1
  have hpt : ∀ σ : Samples n, g (σ v) = ∏ i, f i (σ i) := by
    intro σ
    rw [Finset.prod_eq_single v (fun b _ hb => by simp [f, hb]) (by simp)]
    simp [f]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), sampleLaw, integral_fintype_prod_eq_prod f,
    Finset.prod_eq_single v (fun b _ hb => by simp [f, hb]) (by simp)]
  simp [f]

omit [NeZero n] in
lemma size_eq_sum (k : Fin n) (u : Config n) :
    (size n k u : ℝ) = ∑ w, if u w = k then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]; rfl

/-- `𝔼[N_k'] = ∑_v p_{v,k}`. -/
lemma integral_size_update (c : Config n) (k : Fin n) :
    ∫ σ, (size n k (update n c σ) : ℝ) ∂(sampleLaw n) = ∑ v, lp n c v k := by
  simp only [size_eq_sum]
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← integral_indicator_lab]
  exact integral_one_agent n v (fun p => if lab n c v p = k then (1 : ℝ) else 0)

/-- Bias–variance: `𝔼∑_k (N_k' - z_k)² = ∑_k (m_k - z_k)² + ∑_v (1 - ∑_k p_{v,k}²)`. -/
lemma integral_sq_dist (c : Config n) (z : Fin n → ℝ) :
    ∫ σ, (∑ k, ((size n k (update n c σ) : ℝ) - z k) ^ 2) ∂(sampleLaw n)
      = ∑ k, (∑ v, lp n c v k - z k) ^ 2 + ∑ v, (1 - ∑ k, lp n c v k ^ 2) := by
  have hpt : ∀ σ : Samples n, (∑ k, ((size n k (update n c σ) : ℝ) - z k) ^ 2)
      = (∑ k, (size n k (update n c σ) : ℝ) ^ 2) + ∑ k, ((-2 * z k) * (size n k (update n c σ) : ℝ))
        + ∑ k, z k ^ 2 := by
    intro σ
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (Integrable.of_finite) (integrable_const _),
    integral_add Integrable.of_finite Integrable.of_finite, integral_sizes_sq,
    integral_finsetSum _ fun _ _ => Integrable.of_finite, integral_const, probReal_univ, one_smul]
  simp only [integral_const_mul, integral_size_update]
  have : ∀ k, (∑ v, lp n c v k - z k) ^ 2
      = (∑ v, lp n c v k) ^ 2 + (-2 * z k) * ∑ v, lp n c v k + z k ^ 2 := fun k => by ring
  simp only [this, Finset.sum_add_distrib]
  ring

/-- With `D ≤ B`: `𝔼∑_k (N_k' - z_k)² ≤ ∑_k (m_k - z_k)² + 2D`. -/
lemma integral_sq_dist_le (c : Config n) (z : Fin n → ℝ) :
    ∫ σ, (∑ k, ((size n k (update n c σ) : ℝ) - z k) ^ 2) ∂(sampleLaw n)
      ≤ ∑ k, (∑ v, lp n c v k - z k) ^ 2 + 2 * collision n c := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  rw [integral_sq_dist]
  have hB : ∑ v, (1 - ∑ k, lp n c v k ^ 2) ≤ 2 * collision n c := by
    calc ∑ v, (1 - ∑ k, lp n c v k ^ 2) ≤ ∑ _v : Fin n, 2 * (collision n c / n) :=
          Finset.sum_le_sum fun v _ => one_sub_lp_sq_le n c v
      _ = 2 * collision n c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  linarith

/-- The clipped energy of a configuration against `z`: `n⁻¹∑_k (min(N_k, B) - z_k)²`. -/
noncomputable def clipE (B : ℝ) (z : Fin n → ℝ) (u : Config n) : ℝ :=
  (∑ k, (min (size n k u : ℝ) B - z k) ^ 2) / n

/-- The energy of a configuration against `z`: `n⁻¹∑_k (N_k - z_k)²`. -/
noncomputable def energy (z : Fin n → ℝ) (u : Config n) : ℝ :=
  (∑ k, ((size n k u : ℝ) - z k) ^ 2) / n

omit [NeZero n] in
/-- Clipping at `B ≥ z_k` decreases the distance. -/
lemma clipE_le_energy {B : ℝ} {z : Fin n → ℝ} (hz : ∀ k, z k ≤ B) (u : Config n) :
    clipE n B z u ≤ energy n z u := by
  unfold clipE energy
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
  rcases le_total (size n k u : ℝ) B with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have := hz k
    nlinarith

omit [NeZero n] in
lemma clipE_nonneg (B : ℝ) (z : Fin n → ℝ) (u : Config n) : 0 ≤ clipE n B z u :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

omit [NeZero n] in
/-- Changing one agent's label from `u v` to `a` moves each count by at most the two indicators. -/
lemma size_update_agent (u : Config n) (v a k : Fin n) :
    |(size n k (Function.update u v a) : ℝ) - size n k u|
      ≤ (if u v = k then 1 else 0) + (if a = k then 1 else 0) := by
  classical
  simp only [size_eq_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have hrest : ∑ w ∈ Finset.univ.erase v, (if Function.update u v a w = k then (1 : ℝ) else 0)
      = ∑ w ∈ Finset.univ.erase v, (if u w = k then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  rw [hrest, Function.update_self]
  split_ifs <;> norm_num

omit [NeZero n] in
/-- `|(min(s,B) - z)² - (min(s',B) - z)²| ≤ 2B·|s - s'|` for `s, s' ≥ 0` and `0 ≤ z ≤ B`. -/
lemma clip_sq_lip {s s' z B : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (hz0 : 0 ≤ z) (hzB : z ≤ B) :
    |(min s B - z) ^ 2 - (min s' B - z) ^ 2| ≤ 2 * B * |s - s'| := by
  have hm : |min s B - min s' B| ≤ |s - s'| := by
    have := abs_min_sub_min_le_max s B s' B
    simpa using this
  have ha : |min s B - z + (min s' B - z)| ≤ 2 * B := by
    rw [abs_le]
    constructor
    · have := le_min hs (hz0.trans hzB); have := le_min hs' (hz0.trans hzB); linarith
    · have := min_le_right s B; have := min_le_right s' B; linarith
  rw [show (min s B - z) ^ 2 - (min s' B - z) ^ 2
      = (min s B - min s' B) * (min s B - z + (min s' B - z)) by ring, abs_mul]
  calc |min s B - min s' B| * |min s B - z + (min s' B - z)| ≤ |s - s'| * (2 * B) :=
        mul_le_mul hm ha (abs_nonneg _) (abs_nonneg _)
    _ = 2 * B * |s - s'| := by ring

omit [NeZero n] in
/-- One agent's label changes the clipped energy by at most `4B/n`. -/
lemma clipE_update_agent {B : ℝ} {z : Fin n → ℝ} (hz0 : ∀ k, 0 ≤ z k) (hzB : ∀ k, z k ≤ B)
    (u : Config n) (v a : Fin n) :
    |clipE n B z (Function.update u v a) - clipE n B z u| ≤ 4 * B / n := by
  classical
  unfold clipE
  rw [← sub_div, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |(min (size n k (Function.update u v a) : ℝ) B - z k) ^ 2 - (min (size n k u : ℝ) B - z k) ^ 2|
      ≤ ∑ k, 2 * B * ((if u v = k then 1 else 0) + (if a = k then 1 else 0)) :=
        Finset.sum_le_sum fun k _ =>
          (clip_sq_lip (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hz0 k) (hzB k)).trans
            (mul_le_mul_of_nonneg_left (size_update_agent n u v a k) (by
              have := hz0 k; have := hzB k; linarith))
    _ = 4 * B := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ite_true]; ring

omit [NeZero n] in
lemma update_set_self (c : Config n) (σ : Samples n) (v : Fin n) :
    update n c (Function.update σ v (v, v)) = Function.update (update n c σ) v (c v) := by
  funext w
  by_cases hw : w = v
  · subst hw; simp [update]
  · simp [update, Function.update_of_ne hw]

/-- **Variance of the clipped energy:** `Var(Ψ̃') ≤ (4B/n)²·D`. -/
theorem variance_clipE (c : Config n) {B : ℝ} {z : Fin n → ℝ} (hz0 : ∀ k, 0 ≤ z k)
    (hzB : ∀ k, z k ≤ B) :
    ∫ σ, (clipE n B z (update n c σ) - ∫ σ', clipE n B z (update n c σ') ∂(sampleLaw n)) ^ 2
        ∂(sampleLaw n) ≤ (4 * B / n) ^ 2 * collision n c := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hes := efron_stein (pairLaw n) n (fun σ => clipE n B z (update n c σ)) (fun v => (v, v))
  refine hes.trans ?_
  -- Each agent's term.
  have hterm : ∀ v : Fin n, ∫ σ, (clipE n B z (update n c σ)
        - clipE n B z (update n c (Function.update σ v (v, v)))) ^ 2 ∂(sampleLaw n)
      ≤ (4 * B / n) ^ 2 * (collision n c / n) := by
    intro v
    have hpt : ∀ σ : Samples n, (clipE n B z (update n c σ)
        - clipE n B z (update n c (Function.update σ v (v, v)))) ^ 2
        ≤ (4 * B / n) ^ 2 * (if lab n c v (σ v) = c v then 0 else 1) := by
      intro σ
      rw [update_set_self]
      by_cases h : lab n c v (σ v) = c v
      · have : Function.update (update n c σ) v (c v) = update n c σ := by
          rw [← h]; exact Function.update_eq_self v _
        rw [this, sub_self, if_pos h]; simp
      · rw [if_neg h, mul_one, ← sq_abs, abs_sub_comm]
        exact pow_le_pow_left₀ (abs_nonneg _) (clipE_update_agent n hz0 hzB _ v (c v)) 2
    have hind : ∫ σ, (4 * B / n) ^ 2 * (if lab n c v (σ v) = c v then (0 : ℝ) else 1) ∂(sampleLaw n)
        = (4 * B / n) ^ 2 * (1 - lp n c v (c v)) := by
      rw [integral_const_mul]
      congr 1
      rw [integral_one_agent n v (fun p => if lab n c v p = c v then (0 : ℝ) else 1)]
      have h01 : ∀ p, (if lab n c v p = c v then (0 : ℝ) else 1)
          = 1 - (if lab n c v p = c v then 1 else 0) := by
        intro p; split_ifs <;> norm_num
      simp_rw [h01]
      rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
        one_smul, integral_indicator_lab]
    have hlp : 1 - lp n c v (c v) ≤ collision n c / n := by
      have hp := lab_prob_in n c v (c v) rfl
      rw [lp, hp]
      have := sq_nonneg ((size n (c v) c : ℝ) / n)
      linarith
    calc _ ≤ ∫ σ, (4 * B / n) ^ 2 * (if lab n c v (σ v) = c v then (0 : ℝ) else 1) ∂(sampleLaw n) :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = (4 * B / n) ^ 2 * (1 - lp n c v (c v)) := hind
      _ ≤ (4 * B / n) ^ 2 * (collision n c / n) := mul_le_mul_of_nonneg_left hlp (sq_nonneg _)
  calc ∑ v, ∫ σ, (clipE n B z (update n c σ)
        - clipE n B z (update n c (Function.update σ v (v, v)))) ^ 2 ∂(sampleLaw n)
      ≤ ∑ _v : Fin n, (4 * B / n) ^ 2 * (collision n c / n) := Finset.sum_le_sum fun v _ => hterm v
    _ = (4 * B / n) ^ 2 * collision n c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

end ReportFacts.TwoChoices

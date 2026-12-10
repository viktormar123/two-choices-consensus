import ReportFacts.Completion.Statements

/-!
# F2: the one-round variance of the bias on the pair set

For `w = e_i - e_j`, the per-agent variance is `a + b - (a - b)²` with `a = p_{v,i}`, `b = p_{v,j}`.

* Upper bound: `a + b - (a-b)² ≤ 2(a(1-a) + b(1-b))`, so `wvar ≤ 2(gvar_i + gvar_j) ≤ 24.08x²/n` by `gvar_le`.
* Lower bound: the per-agent variance is at least `a(1-a)` and at least `b(1-b)`.
  - If `x ≤ n/10`, an agent of `i` has `a = 1 - D/n + (N_i/n)²` with `a ≥ 0.899` and `1 - a ≥ 0.59x/n`, so its
    variance is `≥ 0.5x/n`; summing over the `> 1.8x` agents of `i ∪ j` gives `≥ 0.9x²/n`.
  - If `x > n/10`, an agent of `i` has `b = (N_j/n)²` and `b(1-b) ≥ (N_j/n)²(N_i/n)` (as `N_i + N_j ≤ n`); summing
    gives `≥ 2N_i²N_j²/n³ ≥ 2·0.9⁴x⁴/n³ ≥ 0.013x²/n`.
-/

open Real MeasureTheory ProbabilityTheory Finset

namespace ReportFacts.CompletionProof

open TwoChoices

section

set_option linter.unusedSectionVars false

variable (n : ℕ) [NeZero n]

lemma pairW_sum1 (c : Config n) (v i j : Fin n) (hij : i ≠ j) :
    ∑ k, lp n c v k * pairW i j k = lp n c v i - lp n c v j := by
  have h : ∀ k, lp n c v k * pairW i j k
      = (if k = i then lp n c v i else 0) - (if k = j then lp n c v j else 0) := by
    intro k
    unfold pairW
    by_cases hi : k = i
    · subst hi; simp [hij]
    · by_cases hj : k = j
      · subst hj; simp [hi]
      · simp [hi, hj]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp

lemma pairW_sum2 (c : Config n) (v i j : Fin n) (hij : i ≠ j) :
    ∑ k, lp n c v k * pairW i j k ^ 2 = lp n c v i + lp n c v j := by
  have h : ∀ k, lp n c v k * pairW i j k ^ 2
      = (if k = i then lp n c v i else 0) + (if k = j then lp n c v j else 0) := by
    intro k
    unfold pairW
    by_cases hi : k = i
    · subst hi; simp [hij]
    · by_cases hj : k = j
      · subst hj; simp [hi]
      · simp [hi, hj]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp

lemma lp_add_le (c : Config n) (v i j : Fin n) (hij : i ≠ j) : lp n c v i + lp n c v j ≤ 1 := by
  rw [← lp_sum n c v, ← Finset.sum_pair hij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => lp_nonneg n c v k

lemma wvar_pairW (c : Config n) (i j : Fin n) (hij : i ≠ j) :
    wvar n c (pairW i j) = ∑ v, (lp n c v i + lp n c v j - (lp n c v i - lp n c v j) ^ 2) := by
  unfold wvar
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pairW_sum1 n c v i j hij, pairW_sum2 n c v i j hij]

lemma size_add_le (c : Config n) (i j : Fin n) (hij : i ≠ j) : size n i c + size n j c ≤ n := by
  unfold size
  rw [← Finset.card_union_of_disjoint]
  · exact (Finset.card_le_univ _).trans (by simp)
  · rw [Finset.disjoint_filter]; intro v _ h1 h2; exact hij (h1.symm.trans h2)

/-- Sum over the agents of `i` and of `j` with per-agent lower bounds. -/
lemma sum_ge_groups (c : Config n) (i j : Fin n) (hij : i ≠ j) (f : Fin n → ℝ) (hf : ∀ v, 0 ≤ f v)
    (Li Lj : ℝ) (hi : ∀ v, c v = i → Li ≤ f v) (hj : ∀ v, c v = j → Lj ≤ f v) :
    (size n i c : ℝ) * Li + (size n j c : ℝ) * Lj ≤ ∑ v, f v := by
  set Si := Finset.univ.filter fun v => c v = i
  set Sj := Finset.univ.filter fun v => c v = j
  have hdisj : Disjoint Si Sj := by
    rw [Finset.disjoint_filter]; intro v _ h1 h2; exact hij (h1.symm.trans h2)
  have h1 : (Si.card : ℝ) * Li ≤ ∑ v ∈ Si, f v := by
    have := Finset.card_nsmul_le_sum Si f Li fun v hv => hi v (Finset.mem_filter.1 hv).2
    simpa [nsmul_eq_mul] using this
  have h2 : (Sj.card : ℝ) * Lj ≤ ∑ v ∈ Sj, f v := by
    have := Finset.card_nsmul_le_sum Sj f Lj fun v hv => hj v (Finset.mem_filter.1 hv).2
    simpa [nsmul_eq_mul] using this
  have h3 : ∑ v ∈ Si ∪ Sj, f v ≤ ∑ v, f v :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hf v
  rw [Finset.sum_union hdisj] at h3
  change (Si.card : ℝ) * Li + (Sj.card : ℝ) * Lj ≤ _
  linarith

end

/-! ### Scalar facts -/

lemma term_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) : 0 ≤ a + b - (a - b) ^ 2 := by
  nlinarith [mul_nonneg ha hb]

lemma term_ge_left {a b : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hab : a + b ≤ 1) :
    a * (1 - a) ≤ a + b - (a - b) ^ 2 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg hb (by linarith : (0 : ℝ) ≤ 1 - b)]

lemma term_ge_right {a b : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hab : a + b ≤ 1) :
    b * (1 - b) ≤ a + b - (a - b) ^ 2 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 - a)]

lemma term_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    a + b - (a - b) ^ 2 ≤ 2 * (a * (1 - a) + b * (1 - b)) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (by linarith : (0 : ℝ) ≤ 1 - (a + b))]

/-- Small case, per agent: `a(1-a) ≥ t/2` for `a = 1 - s + r²`. -/
lemma small_agent {s r t a : ℝ} (ht : t ≤ 1 / 10) (hr0 : 0 ≤ r) (hr : r < 2 * t) (hs1 : 0.99 * t ≤ s)
    (hs2 : s < 1.01 * t) (ha : a = 1 - s + r ^ 2) : t / 2 ≤ a * (1 - a) := by
  have ht0 : 0 < t := by linarith
  have hr2 : r ^ 2 ≤ 4 * t ^ 2 := by nlinarith
  have h1 : 0.59 * t ≤ 1 - a := by rw [ha]; nlinarith
  have h2 : 0.899 ≤ a := by rw [ha]; nlinarith [sq_nonneg r]
  have h3 : 0.899 * (0.59 * t) ≤ a * (1 - a) :=
    mul_le_mul h2 h1 (by positivity) (by linarith)
  linarith

/-- Large case, per agent: `b(1-b) ≥ ρ ω²` for `b = ω²`, `ρ + ω ≤ 1`. -/
lemma large_agent {ρ ω : ℝ} (hρ : 0 ≤ ρ) (hω : 0 ≤ ω) (hsum : ρ + ω ≤ 1) :
    ω ^ 2 * ρ ≤ ω ^ 2 * (1 - ω ^ 2) := by
  have hω1 : ω ≤ 1 := by linarith
  have : ρ ≤ 1 - ω ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left this (sq_nonneg ω)

/-! ### The statement -/

theorem pairVar_proved : PairVar_stmt := by
  intro n _ x i j hij c hc
  obtain ⟨hi1, hj1, hi2, hj2, hD1, hD2⟩ := hc
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set u : ℝ := (size n i c : ℝ) with hu
  set w : ℝ := (size n j c : ℝ) with hw
  set D : ℝ := collision n c with hD
  have hu0 : 0 ≤ u := Nat.cast_nonneg _
  have hw0 : 0 ≤ w := Nat.cast_nonneg _
  have hx0 : 0 < x := by linarith
  have hD0 : 0 ≤ D := collision_nonneg n c
  have huw : u + w ≤ n := by
    have := size_add_le n c i j hij
    simp only [hu, hw]; exact_mod_cast this
  have hterm0 : ∀ v, 0 ≤ lp n c v i + lp n c v j - (lp n c v i - lp n c v j) ^ 2 := fun v =>
    term_nonneg (lp_nonneg n c v i) (lp_nonneg n c v j) (lp_add_le n c v i j hij)
  rw [wvar_pairW n c i j hij]
  constructor
  · -- lower bound
    by_cases hsmall : x ≤ n / 10
    · set t := x / n with ht
      have htn : t ≤ 1 / 10 := by rw [ht, div_le_iff₀ hn]; linarith
      have hs1 : 0.99 * t ≤ D / n := by rw [ht, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hD1 hn.le
      have hs2 : D / n < 1.01 * t := by rw [ht, ← mul_div_assoc]; exact div_lt_div_of_pos_right hD2 hn
      have hown : ∀ (k : Fin n) (v : Fin n), c v = k → (size n k c : ℝ) < 2 * x →
          t / 2 ≤ lp n c v k * (1 - lp n c v k) := by
        intro k v hv hk
        refine small_agent htn (div_nonneg (Nat.cast_nonneg _) hn.le) ?_ hs1 hs2
          (lab_prob_in n c v k hv)
        rw [ht, ← mul_div_assoc]; exact div_lt_div_of_pos_right hk hn
      have hsum := sum_ge_groups n c i j hij _ hterm0 (t / 2) (t / 2)
        (fun v hv => (hown i v hv hi2).trans
          (term_ge_left (lp_nonneg n c v j) (lp_nonneg n c v i) (lp_add_le n c v i j hij)))
        (fun v hv => (hown j v hv hj2).trans
          (term_ge_right (lp_nonneg n c v j) (lp_nonneg n c v i) (lp_add_le n c v i j hij)))
      refine le_trans ?_ hsum
      rw [← hu, ← hw, ht]
      have : 1e-5 * x ^ 2 / n ≤ (0.9 * x) * (x / n / 2) + (0.9 * x) * (x / n / 2) := by
        rw [show (0.9 * x) * (x / n / 2) + (0.9 * x) * (x / n / 2) = 0.9 * x ^ 2 / n by ring]
        exact div_le_div_of_nonneg_right (by nlinarith) hn.le
      have hxn : 0 ≤ x / n / 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hi1.le hxn, mul_le_mul_of_nonneg_right hj1.le hxn]
    · push Not at hsmall
      set ρ := u / n with hρ
      set ω := w / n with hω
      have hρ0 : 0 ≤ ρ := div_nonneg hu0 hn.le
      have hω0 : 0 ≤ ω := div_nonneg hw0 hn.le
      have hρω : ρ + ω ≤ 1 := by rw [hρ, hω, ← add_div, div_le_one hn]; exact huw
      have hpi : ∀ v, c v = j → lp n c v i = ρ ^ 2 := fun v hv =>
        lab_prob_out n c v i (by rw [hv]; exact Ne.symm hij) |>.trans (by rw [hρ])
      have hpj : ∀ v, c v = i → lp n c v j = ω ^ 2 := fun v hv =>
        lab_prob_out n c v j (by rw [hv]; exact hij) |>.trans (by rw [hω])
      have hsum := sum_ge_groups n c i j hij _ hterm0 (ω ^ 2 * ρ) (ρ ^ 2 * ω)
        (fun v hv => by
          have := term_ge_right (lp_nonneg n c v j) (lp_nonneg n c v i) (lp_add_le n c v i j hij)
          rw [hpj v hv] at this ⊢
          exact (large_agent hρ0 hω0 hρω).trans this)
        (fun v hv => by
          have := term_ge_left (lp_nonneg n c v j) (lp_nonneg n c v i) (lp_add_le n c v i j hij)
          rw [hpi v hv] at this ⊢
          exact (large_agent hω0 hρ0 (by linarith)).trans this)
      refine le_trans ?_ hsum
      rw [← hu, ← hw]
      -- `u·ω²ρ + w·ρ²ω = 2 n ρ²ω²`; with `ρ, ω > 0.9 t`, `t = x/n > 1/10`.
      have hu' : u = n * ρ := by rw [hρ]; field_simp
      have hw' : w = n * ω := by rw [hω]; field_simp
      set t := x / n with ht
      have hx' : x = n * t := by rw [ht]; field_simp
      rw [hu', hw', hx']
      have ht1 : 1 / 10 < t := by rw [ht, lt_div_iff₀ hn]; linarith
      have hρt : 0.9 * t < ρ := by
        rw [hρ, lt_div_iff₀ hn]; nlinarith
      have hωt : 0.9 * t < ω := by
        rw [hω, lt_div_iff₀ hn]; nlinarith
      have h9 : (0 : ℝ) ≤ 0.9 * t := by linarith
      have hρ2 : (0.9 * t) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ h9 hρt.le 2
      have hω2 : (0.9 * t) ^ 2 ≤ ω ^ 2 := pow_le_pow_left₀ h9 hωt.le 2
      have hprod : (0.9 * t) ^ 2 * (0.9 * t) ^ 2 ≤ ρ ^ 2 * ω ^ 2 :=
        mul_le_mul hρ2 hω2 (sq_nonneg _) (sq_nonneg _)
      have ht2 : 1 / 100 ≤ t ^ 2 := by nlinarith
      have ht4 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg t)
      have hkey : 1e-5 * t ^ 2 ≤ 2 * (ρ ^ 2 * ω ^ 2) := by
        have : (0.9 * t) ^ 2 * (0.9 * t) ^ 2 = 0.6561 * (t ^ 2 * t ^ 2) := by ring
        nlinarith [sq_nonneg t]
      have hlhs : 1e-5 * (↑n * t) ^ 2 / ↑n = n * (1e-5 * t ^ 2) := by field_simp
      have hrhs : ↑n * ρ * (ω ^ 2 * ρ) + ↑n * ω * (ρ ^ 2 * ω) = n * (2 * (ρ ^ 2 * ω ^ 2)) := by ring
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_left hkey hn.le
  · -- upper bound
    have hle : ∑ v, (lp n c v i + lp n c v j - (lp n c v i - lp n c v j) ^ 2)
        ≤ 2 * (gvar n i c + gvar n j c) := by
      unfold gvar
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ =>
        term_le (lp_nonneg n c v i) (lp_nonneg n c v j) (lp_add_le n c v i j hij)
    have hgi := gvar_le n c i
    have hgj := gvar_le n c j
    rw [← hu, ← hD] at hgi
    rw [← hw, ← hD] at hgj
    refine hle.trans ?_
    have hb : 2 * ((u * D + u ^ 2) / n + (w * D + w ^ 2) / n) ≤ 25 * x ^ 2 / n := by
      rw [← add_div, mul_div_assoc', div_le_div_iff_of_pos_right hn]
      nlinarith [mul_le_mul hi2.le hD2.le hD0 (by linarith : (0 : ℝ) ≤ 2 * x),
        mul_le_mul hj2.le hD2.le hD0 (by linarith : (0 : ℝ) ≤ 2 * x),
        mul_le_mul hi2.le hi2.le hu0 (by linarith : (0 : ℝ) ≤ 2 * x),
        mul_le_mul hj2.le hj2.le hw0 (by linarith : (0 : ℝ) ≤ 2 * x)]
    linarith

end ReportFacts.CompletionProof

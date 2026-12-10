import ReportFacts.Completion.Statements
import ReportFacts.EnergyDrift

/-!
# F3: tangent-line lower bound for `D`

With `a_k = gmean_k`, `tw_k = 2a_k/n`, `tconst = ∑a_k²/n`:
(a) `D(c') ≥ S_{tw}(c') - tconst` pointwise, from `N'² ≥ 2aN' - a²`;
(b) `D ≤ wmean(tw) - tconst`, from `∑a_k² ≥ ∑N_k²` (Cauchy–Schwarz `(∑N²)² ≤ ∑N·∑N³`);
(c) `wvar(tw) ≤ 16D²/n`, since each variance is at most the second moment about `w_{c v}`;
(d) `|tw_k| ≤ 4`, since `0 ≤ a_k ≤ 2N_k ≤ 2n`.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.CompletionProof

open TwoChoices

section

variable (n : ℕ) [NeZero n]

lemma tangent_gmean_eq (c : Config n) (k : Fin n) :
    gmean n k c = (size n k c : ℝ) * (1 - collision n c / n) + (size n k c : ℝ) ^ 2 / n :=
  lp_sum_agents n c k

omit [NeZero n] in
lemma tangent_gmean_nonneg (c : Config n) (k : Fin n) : 0 ≤ gmean n k c :=
  Finset.sum_nonneg fun v _ => lp_nonneg n c v k

lemma tangent_gmean_le (c : Config n) (k : Fin n) : gmean n k c ≤ 2 * size n k c := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hN : (size n k c : ℝ) ≤ n := by exact_mod_cast size_le n k c
  have hN0 : (0 : ℝ) ≤ size n k c := Nat.cast_nonneg _
  have hD : 0 ≤ collision n c / n := div_nonneg (collision_nonneg n c) hn.le
  rw [tangent_gmean_eq]
  have h1 : (size n k c : ℝ) ^ 2 / n ≤ size n k c := by
    rw [div_le_iff₀ hn, sq]; exact mul_le_mul_of_nonneg_left hN hN0
  nlinarith

lemma tangent_size_sq_le (c : Config n) (k : Fin n) : (size n k c : ℝ) ^ 2 ≤ n * collision n c := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  rw [collision, mul_div_cancel₀ _ hn.ne']
  exact Finset.single_le_sum (f := fun k => (size n k c : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k)

omit [NeZero n] in
lemma tangent_tw_nonneg (c : Config n) (k : Fin n) : 0 ≤ tw n c k := by
  unfold tw
  have := tangent_gmean_nonneg n c k
  positivity

lemma tangent_tw_le (c : Config n) (k : Fin n) : tw n c k ≤ 4 * size n k c / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  unfold tw
  have := tangent_gmean_le n c k
  rw [div_le_div_iff_of_pos_right hn]
  linarith

/-- (a) -/
lemma tangent_a (c : Config n) (σ : Samples n) :
    wsum n (update n c σ) (tw n c) - tconst n c ≤ collision n (update n c σ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  unfold wsum tconst tw collision
  rw [sub_le_iff_le_add, ← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [le_div_iff₀ hn]
  have hk : 2 * gmean n k c / n * size n k (update n c σ) * n
      = 2 * gmean n k c * size n k (update n c σ) := by field_simp
  rw [hk]
  nlinarith [sq_nonneg ((size n k (update n c σ) : ℝ) - gmean n k c)]

omit [NeZero n] in
lemma tangent_wmean (c : Config n) : wmean n c (tw n c) = 2 * tconst n c := by
  unfold wmean tconst tw gmean
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

omit [NeZero n] in
/-- `(∑N²)² ≤ n·∑N³`. -/
lemma tangent_cs (c : Config n) :
    (∑ k, (size n k c : ℝ) ^ 2) ^ 2 ≤ n * ∑ k, (size n k c : ℝ) ^ 3 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => √(size n k c : ℝ))
    (fun k => √(size n k c : ℝ) * (size n k c : ℝ))
  have hs : ∀ k, (√(size n k c : ℝ)) ^ 2 = size n k c := fun k => Real.sq_sqrt (Nat.cast_nonneg _)
  have e1 : ∀ k, √(size n k c : ℝ) * (√(size n k c : ℝ) * (size n k c : ℝ)) = (size n k c : ℝ) ^ 2 := by
    intro k; rw [← mul_assoc, ← sq, hs]; ring
  have e2 : ∀ k, (√(size n k c : ℝ) * (size n k c : ℝ)) ^ 2 = (size n k c : ℝ) ^ 3 := by
    intro k; rw [mul_pow, hs]; ring
  simp only [e1, e2, hs] at h
  rwa [sum_size n c] at h

/-- (b) -/
lemma tangent_b (c : Config n) : collision n c ≤ wmean n c (tw n c) - tconst n c := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  rw [tangent_wmean]
  have key : ∑ k, (size n k c : ℝ) ^ 2 ≤ ∑ k, gmean n k c ^ 2 := by
    set D := collision n c
    have hD : D * n = ∑ k, (size n k c : ℝ) ^ 2 := by
      simp only [D, collision]; field_simp
    have hlow : ∀ k, (size n k c : ℝ) ^ 2 + 2 / n * ((size n k c : ℝ) ^ 3 - D * (size n k c : ℝ) ^ 2)
        ≤ gmean n k c ^ 2 := by
      intro k
      rw [tangent_gmean_eq]
      have e : (size n k c : ℝ) * (1 - D / n) + (size n k c : ℝ) ^ 2 / n
          = (size n k c : ℝ) * (1 + ((size n k c : ℝ) - D) / n) := by field_simp; ring
      rw [e, mul_pow]
      have e2 : (size n k c : ℝ) ^ 2 + 2 / n * ((size n k c : ℝ) ^ 3 - D * (size n k c : ℝ) ^ 2)
          = (size n k c : ℝ) ^ 2 * (1 + 2 * (((size n k c : ℝ) - D) / n)) := by field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (((size n k c : ℝ) - D) / n)])
        (sq_nonneg _)
    refine le_trans ?_ (Finset.sum_le_sum fun k _ => hlow k)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcs := tangent_cs n c
    have : 0 ≤ ∑ k, (size n k c : ℝ) ^ 3 - D * ∑ k, (size n k c : ℝ) ^ 2 := by
      rw [← hD]
      have : D * n * (D * n) ≤ n * ∑ k, (size n k c : ℝ) ^ 3 := by rw [← sq, hD]; exact hcs
      have : D * (D * n) ≤ ∑ k, (size n k c : ℝ) ^ 3 := by
        by_contra h; push Not at h; nlinarith
      linarith
    have : 0 ≤ 2 / (n : ℝ) := by positivity
    nlinarith
  unfold tconst collision
  have : (2 * ((∑ k, gmean n k c ^ 2) / n) - (∑ k, gmean n k c ^ 2) / n) = (∑ k, gmean n k c ^ 2) / n := by
    ring
  rw [this]
  exact div_le_div_of_nonneg_right key hn.le

omit [NeZero n] in
/-- Variance is at most the second moment about any point. -/
lemma tangent_var_le (p w : Fin n → ℝ) (hp : ∑ k, p k = 1) (m : ℝ) :
    ∑ k, p k * w k ^ 2 - (∑ k, p k * w k) ^ 2 ≤ ∑ k, p k * (w k - m) ^ 2 := by
  have e : ∑ k, p k * (w k - m) ^ 2 = ∑ k, p k * w k ^ 2 - 2 * m * ∑ k, p k * w k + m ^ 2 := by
    have : ∀ k, p k * (w k - m) ^ 2 = p k * w k ^ 2 - 2 * m * (p k * w k) + m ^ 2 * p k := by
      intro k; ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp]
    ring
  rw [e]
  nlinarith [sq_nonneg (∑ k, p k * w k - m)]

lemma tangent_diff_sq (x y B : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxB : x ^ 2 ≤ B) (hyB : y ^ 2 ≤ B) :
    (x - y) ^ 2 ≤ B := by
  rcases le_total x y with h | h
  · nlinarith
  · nlinarith

lemma tangent_tw_sq_le (c : Config n) (k : Fin n) : tw n c k ^ 2 ≤ 16 * collision n c / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have h0 := tangent_tw_nonneg n c k
  have h1 := tangent_tw_le n c k
  have h2 := tangent_size_sq_le n c k
  calc tw n c k ^ 2 ≤ (4 * size n k c / n) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 16 * (size n k c : ℝ) ^ 2 / n / n := by ring
    _ ≤ 16 * (n * collision n c) / n / n := by gcongr
    _ = 16 * collision n c / n := by field_simp

/-- (c) -/
lemma tangent_c (c : Config n) : wvar n c (tw n c) ≤ 16 * collision n c ^ 2 / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set D := collision n c
  have hD0 : 0 ≤ D := collision_nonneg n c
  have hv : ∀ v, ∑ k, lp n c v k * tw n c k ^ 2 - (∑ k, lp n c v k * tw n c k) ^ 2
      ≤ 16 * D / n * (D / n) := by
    intro v
    refine (tangent_var_le n (lp n c v) (tw n c) (lp_sum n c v) (tw n c (c v))).trans ?_
    have hterm : ∀ k, lp n c v k * (tw n c k - tw n c (c v)) ^ 2
        ≤ 16 * D / n * ((size n k c : ℝ) / n) ^ 2 := by
      intro k
      by_cases hk : c v = k
      · subst hk; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero]
        have : 0 ≤ D / n := div_nonneg hD0 hn.le
        positivity
      · have hp : lp n c v k = ((size n k c : ℝ) / n) ^ 2 := lab_prob_out n c v k hk
        rw [hp, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (tangent_diff_sq _ _ _ (tangent_tw_nonneg n c k) (tangent_tw_nonneg n c (c v))
            (tangent_tw_sq_le n c k) (tangent_tw_sq_le n c (c v))) (sq_nonneg _)
    refine (Finset.sum_le_sum fun k _ => hterm k).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    congr 1
    simp only [D, collision, div_pow]
    rw [← Finset.sum_div]
    field_simp
  unfold wvar
  refine (Finset.sum_le_sum fun v _ => hv v).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- (d) -/
lemma tangent_d (c : Config n) (k : Fin n) : |tw n c k| ≤ 4 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  rw [abs_of_nonneg (tangent_tw_nonneg n c k)]
  refine (tangent_tw_le n c k).trans ?_
  rw [div_le_iff₀ hn]
  have : (size n k c : ℝ) ≤ n := by exact_mod_cast size_le n k c
  linarith

end

theorem tangent_proved : Tangent_stmt := fun n _ c =>
  ⟨tangent_a n c, tangent_b n c, tangent_c n c, tangent_d n c⟩

end ReportFacts.CompletionProof

import ReportFacts.QUpper.EntropyRestart

/-!
# One label after one round: generating function, mean, and the two exponential bounds of the completion

For a label `k` with `z = N_k` holders, `x = z/n` and `S = ∑_j (N_j/n)^q`, the new count is a sum of
independent Bernoulli variables, `z` of them with mean `x^q + 1 - S` and `n - z` with mean `x^q`.

* `integral_exp_size`: its generating function.
* `integral_size`: its mean `z(1 - S) + z x^{q-1}`.
* `max_mgf` (monograph eq. `fin:maxmgf`, θ = log(3/2)): if `2S ≤ x^{q-1}` (outside the norm gate),
  `𝔼 e^{-θN'_k} ≤ e^{-θz - z x^{q-1}/12}`.
* `weak_mgf` (monograph eq. `fin:weakmgf`): if `2x^{q-1} ≤ S`, `𝔼 e^{θN'_k} ≤ e^{θz}`.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace ReportFacts.QSample

open ReportFacts.QUpper

variable (n q : ℕ) [NeZero n] [NeZero q]

omit [NeZero n] in
lemma size_le (c : Config n) (k : Fin n) : size n k c ≤ n :=
  (card_filter_le _ _).trans (by simp)

omit [NeZero n] [NeZero q] in
lemma prod_plab (c : Config n) (k : Fin n) (f : ℝ → ℝ) :
    ∏ v, f (plab n q c v k)
      = f (pk n q c k + (1 - ssum n q c)) ^ size n k c * f (pk n q c k) ^ (n - size n k c) := by
  classical
  rw [← prod_filter_mul_prod_filter_not univ (fun v => c v = k)]
  have h1 : ∏ v ∈ univ.filter (fun v => c v = k), f (plab n q c v k)
      = ∏ v ∈ univ.filter (fun v => c v = k), f (pk n q c k + (1 - ssum n q c)) :=
    prod_congr rfl fun v hv => by unfold plab; rw [if_pos (mem_filter.1 hv).2]
  have h2 : ∏ v ∈ univ.filter (fun v => ¬ c v = k), f (plab n q c v k)
      = ∏ v ∈ univ.filter (fun v => ¬ c v = k), f (pk n q c k) :=
    prod_congr rfl fun v hv => by unfold plab; rw [if_neg (mem_filter.1 hv).2, add_zero]
  rw [h1, h2, prod_const, prod_const]
  congr 2
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun v => c v = k)
  rw [card_univ, Fintype.card_fin] at this
  have hs : #(univ.filter fun v => c v = k) = size n k c := rfl
  omega

/-- The generating function of one new count. -/
lemma integral_exp_size (c : Config n) (k : Fin n) (s : ℝ) :
    ∫ σ, exp (s * size n k (update n q c σ)) ∂(sampleLaw n q)
      = (1 - (pk n q c k + (1 - ssum n q c)) + (pk n q c k + (1 - ssum n q c)) * exp s) ^ size n k c
        * (1 - pk n q c k + pk n q c k * exp s) ^ (n - size n k c) := by
  rw [integral_size_update n q (fun m => exp (s * m))]
  have : ∀ m : ℕ, exp (s * m) = exp s ^ m := fun m => by rw [← exp_nat_mul, mul_comm]
  simp_rw [this]
  rw [sum_pbw_pow, prod_plab n q c k (fun p => 1 - p + p * exp s)]

/-- The mean of one new count. -/
lemma integral_size (c : Config n) (k : Fin n) :
    ∫ σ, (size n k (update n q c σ) : ℝ) ∂(sampleLaw n q)
      = size n k c * (1 - ssum n q c) + size n k c * ((size n k c : ℝ) / n) ^ (q - 1) := by
  rw [integral_size_update n q (fun m => (m : ℝ)), sum_pbw_card, sum_plab, n_pk]
  ring

lemma one_add_pow_le_exp {u : ℝ} (h : 0 ≤ 1 + u) (m : ℕ) : (1 + u) ^ m ≤ exp (m * u) := by
  calc (1 + u) ^ m ≤ exp u ^ m := pow_le_pow_left₀ h (by linarith [add_one_le_exp u]) m
    _ = exp (m * u) := by rw [← exp_nat_mul]

omit [NeZero n] [NeZero q] in
lemma pk_eq (c : Config n) (k : Fin n) : pk n q c k = ((size n k c : ℝ) / n) ^ q := rfl

/-- `n·x^q = z·x^{q-1}`. -/
lemma n_pk' (c : Config n) (k : Fin n) :
    (n : ℝ) * ((size n k c : ℝ) / n) ^ q = size n k c * ((size n k c : ℝ) / n) ^ (q - 1) :=
  n_pk n q c k

/-- **Outside the norm gate the label drifts up** (monograph eq. `fin:maxmgf`). With `θ = log(3/2)`,
`x = N_k/n` and `2S ≤ x^{q-1}`: `𝔼 e^{-θN'_k} ≤ e^{-θN_k - N_k x^{q-1}/12}`. -/
theorem max_mgf (c : Config n) (k : Fin n) (hS : 2 * ssum n q c ≤ ((size n k c : ℝ) / n) ^ (q - 1)) :
    ∫ σ, exp (-log (3 / 2) * size n k (update n q c σ)) ∂(sampleLaw n q)
      ≤ exp (-log (3 / 2) * size n k c - size n k c * ((size n k c : ℝ) / n) ^ (q - 1) / 12) := by
  rw [integral_exp_size]
  have he : exp (-log (3 / 2)) = 2 / 3 := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  rw [he]
  set S := ssum n q c
  set x := (size n k c : ℝ) / n
  set z := size n k c
  have hpk : pk n q c k = x ^ q := rfl
  rw [hpk]
  have hxS : x ^ q ≤ S := pk_le_ssum n q c k
  have hS1 : S ≤ 1 := ssum_le_one n q c
  have hxq0 : 0 ≤ x ^ q := by positivity
  have hxq1 : x ^ q ≤ 1 := by linarith
  have e1 : 1 - (x ^ q + (1 - S)) + (x ^ q + (1 - S)) * (2 / 3) = 2 / 3 * (1 + (S - x ^ q) / 2) := by ring
  have e0 : 1 - x ^ q + x ^ q * (2 / 3) = 1 + -(x ^ q / 3) := by ring
  rw [e1, e0, mul_pow]
  have b1 := one_add_pow_le_exp (u := (S - x ^ q) / 2) (by linarith) z
  have b0 := one_add_pow_le_exp (u := -(x ^ q / 3)) (by linarith) (n - z)
  have h23 : (2 / 3 : ℝ) ^ z = exp (-log (3 / 2) * z) := by
    rw [mul_comm, exp_nat_mul, he]
  rw [h23]
  have hz : (z : ℝ) ≤ n := by exact_mod_cast size_le n c k
  have hcast : ((n - z : ℕ) : ℝ) = n - z := Nat.cast_sub (size_le n c k)
  rw [hcast] at b0
  have hnp := n_pk' n q c k
  have hexp : -log (3 / 2) * z + z * ((S - x ^ q) / 2) + (n - z) * -(x ^ q / 3)
      ≤ -log (3 / 2) * z - z * x ^ (q - 1) / 12 := by
    have hz0 : (0 : ℝ) ≤ z := by positivity
    have : (n : ℝ) * x ^ q = z * x ^ (q - 1) := hnp
    nlinarith [mul_le_mul_of_nonneg_left hS hz0, mul_nonneg hz0 hxq0]
  calc exp (-log (3 / 2) * z) * (1 + (S - x ^ q) / 2) ^ z * (1 + -(x ^ q / 3)) ^ (n - z)
      ≤ exp (-log (3 / 2) * z) * exp (z * ((S - x ^ q) / 2)) * exp ((n - z) * -(x ^ q / 3)) := by
        have h0 : 0 ≤ (1 + -(x ^ q / 3)) ^ (n - z) := pow_nonneg (by linarith) _
        exact mul_le_mul (mul_le_mul_of_nonneg_left b1 (exp_pos _).le) b0 h0 (by positivity)
    _ = exp (-log (3 / 2) * z + z * ((S - x ^ q) / 2) + (n - z) * -(x ^ q / 3)) := by
        rw [← exp_add, ← exp_add]
    _ ≤ _ := exp_le_exp.2 hexp

/-- **After the norm gate a small label is an exponential supermartingale** (monograph eq. `fin:weakmgf`).
With `θ = log(3/2)` and `2x^{q-1} ≤ S`: `𝔼 e^{θN'_k} ≤ e^{θN_k}`. -/
theorem weak_mgf (c : Config n) (k : Fin n) (hS : 2 * ((size n k c : ℝ) / n) ^ (q - 1) ≤ ssum n q c) :
    ∫ σ, exp (log (3 / 2) * size n k (update n q c σ)) ∂(sampleLaw n q)
      ≤ exp (log (3 / 2) * size n k c) := by
  rw [integral_exp_size]
  have he : exp (log (3 / 2)) = 3 / 2 := exp_log (by norm_num)
  rw [he]
  set S := ssum n q c
  set x := (size n k c : ℝ) / n
  set z := size n k c
  have hpk : pk n q c k = x ^ q := rfl
  rw [hpk]
  have hxS : x ^ q ≤ S := pk_le_ssum n q c k
  have hS1 : S ≤ 1 := ssum_le_one n q c
  have hxq0 : 0 ≤ x ^ q := by positivity
  have e1 : 1 - (x ^ q + (1 - S)) + (x ^ q + (1 - S)) * (3 / 2) = 3 / 2 * (1 + -((S - x ^ q) / 3)) := by ring
  have e0 : 1 - x ^ q + x ^ q * (3 / 2) = 1 + x ^ q / 2 := by ring
  rw [e1, e0, mul_pow]
  have b1 := one_add_pow_le_exp (u := -((S - x ^ q) / 3)) (by linarith) z
  have b0 := one_add_pow_le_exp (u := x ^ q / 2) (by linarith) (n - z)
  have h32 : (3 / 2 : ℝ) ^ z = exp (log (3 / 2) * z) := by
    rw [mul_comm, exp_nat_mul, he]
  rw [h32]
  have hcast : ((n - z : ℕ) : ℝ) = n - z := Nat.cast_sub (size_le n c k)
  rw [hcast] at b0
  have hnp := n_pk' n q c k
  have hexp : log (3 / 2) * z + z * -((S - x ^ q) / 3) + (n - z) * (x ^ q / 2) ≤ log (3 / 2) * z := by
    have hz0 : (0 : ℝ) ≤ z := by positivity
    have : (n : ℝ) * x ^ q = z * x ^ (q - 1) := hnp
    nlinarith [mul_le_mul_of_nonneg_left hS hz0, mul_nonneg hz0 hxq0]
  calc exp (log (3 / 2) * z) * (1 + -((S - x ^ q) / 3)) ^ z * (1 + x ^ q / 2) ^ (n - z)
      ≤ exp (log (3 / 2) * z) * exp (z * -((S - x ^ q) / 3)) * exp ((n - z) * (x ^ q / 2)) := by
        have h0 : 0 ≤ (1 + x ^ q / 2) ^ (n - z) := pow_nonneg (by linarith) _
        exact mul_le_mul (mul_le_mul_of_nonneg_left b1 (exp_pos _).le) b0 h0 (by positivity)
    _ = exp (log (3 / 2) * z + z * -((S - x ^ q) / 3) + (n - z) * (x ^ q / 2)) := by
        rw [← exp_add, ← exp_add]
    _ ≤ _ := exp_le_exp.2 hexp

/-- **After the norm gate a small label shrinks in mean.** If `2x^{q-1} ≤ S`, `𝔼 N'_k ≤ N_k(1 - S/2)`. -/
theorem weak_mean (c : Config n) (k : Fin n) (hS : 2 * ((size n k c : ℝ) / n) ^ (q - 1) ≤ ssum n q c) :
    ∫ σ, (size n k (update n q c σ) : ℝ) ∂(sampleLaw n q) ≤ size n k c * (1 - ssum n q c / 2) := by
  rw [integral_size]
  have hz0 : (0 : ℝ) ≤ size n k c := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hS hz0]

end ReportFacts.QSample

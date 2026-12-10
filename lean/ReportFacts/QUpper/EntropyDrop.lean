import ReportFacts.QUpper.QLabel
import ReportFacts.QUpper.PoissonBinomial
import ReportFacts.QUpper.EntropyMean
import ReportFacts.EnergyDrift

/-!
# One round of the entropy restart (monograph Lemma `ne:entropy`, eq. `ne:entropy-drift`)

With `N_k` the group sizes and `ent c = ∑_k N_k log N_k` (`= n log n - n·𝓗(N/n)`), one round of the
`q`-sample rule raises `ent` in mean by at least `1/(24K^{q-2})` when at least two and at most `K` labels
are present (`entropy_step`). The monograph's constant is `1/72`; ours is better because the Jensen gap
`pb_gap` has `2` where the monograph has `6`.

Route, as in the monograph:
* the mean profile `μ_k = N_k(1 - S + (N_k/n)^{q-1})`, `S = ∑_j (N_j/n)^q`, has `∑ μ log μ ≥ ∑ N log N`
  plus the double sum `∑_{ij} N_iN_j(log N_i - log N_j)(w_i - w_j)/(2n)` (`mean_drop`, a quantitative form
  of `entropy_mean_profile` with no sorting);
* each new count `Z_k` is a sum of independent Bernoulli variables, so `𝔼 Z_k log Z_k ≥ μ_k log μ_k +
  Var Z_k/(2(μ_k+1))` (`pb_gap`, `integral_pi_count`);
* if `S ≤ 3/4` the variances give the bound (`small_case`); if `S > 3/4` the row of the largest label in
  the double sum does (`big_case`).
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace ReportFacts.QUpper

/-- Symmetrization of a double sum. -/
lemma sym_double {ι : Type*} (s : Finset ι) (N L w : ι → ℝ) :
    2 * ∑ i ∈ s, ∑ j ∈ s, N i * N j * L i * (w i - w j)
      = ∑ i ∈ s, ∑ j ∈ s, N i * N j * (L i - L j) * (w i - w j) := by
  have h := Finset.sum_comm (s := s) (t := s) (f := fun i j => N i * N j * L i * (w i - w j))
  rw [two_mul]
  nth_rewrite 2 [h]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- **The mean profile, quantitatively.** For `N ≥ 0` with `∑ N = n > 0`, weights `w` and
`μ_i = N_i(1 - (∑_j N_jw_j)/n + w_i) ≥ 0`:
`∑ N log N + ∑_{ij} N_iN_j(log N_i - log N_j)(w_i - w_j)/(2n) ≤ ∑ μ log μ`. -/
lemma mean_drop {ι : Type*} (s : Finset ι) (N w μ : ι → ℝ) (hN : ∀ i ∈ s, 0 ≤ N i) {n : ℝ}
    (hn : ∑ i ∈ s, N i = n) (hn0 : 0 < n)
    (hμ : ∀ i ∈ s, μ i = N i * (1 - (∑ j ∈ s, N j * w j) / n + w i)) (hμ0 : ∀ i ∈ s, 0 ≤ μ i) :
    ∑ i ∈ s, N i * log (N i)
        + (∑ i ∈ s, ∑ j ∈ s, N i * N j * (log (N i) - log (N j)) * (w i - w j)) / (2 * n)
      ≤ ∑ i ∈ s, μ i * log (μ i) := by
  set L : ι → ℝ := fun i => 1 + log (N i) with hL
  -- tangent bound termwise
  have htan : ∀ i ∈ s, N i * log (N i) + L i * (μ i - N i) ≤ μ i * log (μ i) := by
    intro i hi
    rcases (hN i hi).eq_or_lt with h0 | hpos
    · have : μ i = 0 := by rw [hμ i hi, ← h0, zero_mul]
      rw [this, ← h0]; simp
    · exact mul_log_tangent hpos (hμ0 i hi)
  have hsum := sum_le_sum htan
  rw [sum_add_distrib] at hsum
  -- the linear term is the double sum
  set S := ∑ j ∈ s, N j * w j
  have hrow : ∀ i ∈ s, L i * (μ i - N i) = (∑ j ∈ s, N i * N j * L i * (w i - w j)) / n := by
    intro i hi
    have e : ∑ j ∈ s, N i * N j * L i * (w i - w j) = N i * L i * (w i * ∑ j ∈ s, N j - S) := by
      rw [mul_sub]
      simp only [S, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e, hn, hμ i hi]
    field_simp
    ring
  rw [sum_congr rfl hrow, ← sum_div] at hsum
  have hsym := sym_double s N L w
  have hLL : ∀ i j, L i - L j = log (N i) - log (N j) := fun i j => by simp only [hL]; ring
  simp_rw [hLL] at hsym
  rw [← hsym] at *
  have : 2 * (∑ i ∈ s, ∑ j ∈ s, N i * N j * L i * (w i - w j)) / (2 * n)
      = (∑ i ∈ s, ∑ j ∈ s, N i * N j * L i * (w i - w j)) / n := by
    field_simp
  rw [this]
  exact hsum

/-- Each term of the double sum is nonnegative when `w_i = (N_i/n)^k`. -/
lemma double_term_nonneg {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n) (k : ℕ) :
    0 ≤ a * b * (log a - log b) * ((a / n) ^ k - (b / n) ^ k) := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  rcases hb.eq_or_lt with rfl | hb'
  · simp
  have h := pow_log_monovary (div_pos ha' hn) (div_pos hb' hn) k
  rw [log_div ha'.ne' hn.ne', log_div hb'.ne' hn.ne'] at h
  have : (log a - log n - (log b - log n)) = log a - log b := by ring
  rw [this] at h
  have := mul_nonneg (mul_nonneg ha hb) h
  linarith [this]

end ReportFacts.QUpper

namespace ReportFacts.QSample

open ReportFacts.QUpper

variable (n q : ℕ) [NeZero n] [NeZero q]

/-- The entropy potential `∑_k N_k log N_k`. -/
noncomputable def ent (c : Config n) : ℝ := ∑ k, (size n k c : ℝ) * log (size n k c)

/-- `S = ∑_j (N_j/n)^q`, the chance that one agent sees a unanimous sample. -/
noncomputable def ssum (c : Config n) : ℝ := ∑ j, pk n q c j

/-- The chance that agent `v` holds `k` after one round. -/
noncomputable def plab (c : Config n) (v k : Fin n) : ℝ :=
  pk n q c k + if c v = k then 1 - ssum n q c else 0

omit [NeZero n] [NeZero q] in
lemma pk_nonneg (c : Config n) (k : Fin n) : 0 ≤ pk n q c k := by unfold pk; positivity

omit [NeZero q] in
lemma frac_le_one (c : Config n) (k : Fin n) : (size n k c : ℝ) / n ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  rw [div_le_one hn]
  have : size n k c ≤ n := by
    unfold size TwoChoices.size
    exact (card_filter_le _ _).trans (by simp)
  exact_mod_cast this

lemma pk_le_frac (c : Config n) (k : Fin n) : pk n q c k ≤ (size n k c : ℝ) / n :=
  pow_le_of_le_one (by positivity) (frac_le_one n c k) (NeZero.ne q)

lemma ssum_le_one (c : Config n) : ssum n q c ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  calc ssum n q c ≤ ∑ k, (size n k c : ℝ) / n := sum_le_sum fun k _ => pk_le_frac n q c k
    _ = 1 := by rw [← sum_div, TwoChoices.sum_size, div_self hn.ne']

omit [NeZero n] [NeZero q] in
lemma pk_le_ssum (c : Config n) (k : Fin n) : pk n q c k ≤ ssum n q c :=
  single_le_sum (fun j _ => pk_nonneg n q c j) (mem_univ k)

lemma plab_mem (c : Config n) (v k : Fin n) : 0 ≤ plab n q c v k ∧ plab n q c v k ≤ 1 := by
  have h1 := pk_nonneg n q c k
  have h2 := ssum_le_one n q c
  have h3 := pk_le_ssum n q c k
  unfold plab
  split_ifs
  · constructor <;> linarith
  · constructor <;> linarith

/-- The chance that agent `v` holds `k` after one round is `plab`. -/
lemma real_lab (c : Config n) (v k : Fin n) :
    (tupleLaw n q).real {f | lab n q c v f = k} = plab n q c v k := by
  have hm : MeasurableSet {f : Fin q → Fin n | lab n q c v f = k} := (Set.toFinite _).measurableSet
  rw [← integral_indicator_one hm]
  have : ({f | lab n q c v f = k} : Set (Fin q → Fin n)).indicator (1 : (Fin q → Fin n) → ℝ)
      = fun f => (fun j => if j = k then (1 : ℝ) else 0) (lab n q c v f) := by
    ext f
    simp [Set.indicator_apply]
  rw [this, integral_lab]
  unfold plab ssum
  by_cases h : c v = k
  · simp only [h, if_true, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ]
    ring
  · simp only [h, if_false, ite_true, sub_zero, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ]
    ring

/-- The law of one new count: a sum of independent Bernoulli variables with means `plab c v k`. -/
lemma integral_size_update (F : ℕ → ℝ) (c : Config n) (k : Fin n) :
    ∫ σ, F (size n k (update n q c σ)) ∂(sampleLaw n q)
      = ∑ T ∈ (univ : Finset (Fin n)).powerset, pbw univ (fun v => plab n q c v k) T * F #T := by
  classical
  have h := integral_pi_count (tupleLaw n q) (fun v => {f | lab n q c v f = k})
    (fun v => (Set.toFinite _).measurableSet) F
  simp only [real_lab] at h
  rw [← h]
  unfold sampleLaw
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  refine congrArg F ?_
  rw [show size n k (update n q c σ) = #{v | update n q c σ v = k} from rfl]
  convert rfl
  exact Iff.rfl

omit [NeZero n] [NeZero q] in
lemma sum_plab (c : Config n) (k : Fin n) :
    ∑ v, plab n q c v k = n * pk n q c k + size n k c * (1 - ssum n q c) := by
  unfold plab
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite, sum_const_zero,
    add_zero, sum_const, nsmul_eq_mul]
  rfl

lemma n_pk (c : Config n) (k : Fin n) :
    (n : ℝ) * pk n q c k = size n k c * ((size n k c : ℝ) / n) ^ (q - 1) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  obtain ⟨m, hm⟩ : ∃ m, q = m + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne q)).symm⟩
  unfold pk
  rw [hm, pow_succ, Nat.add_sub_cancel]
  field_simp

/-- The double sum of `mean_drop` for the group sizes, with `w_k = (N_k/n)^{q-1}`. -/
noncomputable def dsum (c : Config n) : ℝ :=
  ∑ i, ∑ j, (size n i c : ℝ) * size n j c * (log (size n i c) - log (size n j c))
    * (((size n i c : ℝ) / n) ^ (q - 1) - ((size n j c : ℝ) / n) ^ (q - 1))

omit [NeZero q] in
lemma dsum_nonneg (c : Config n) : 0 ≤ dsum n q c := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    double_term_nonneg (by positivity) (by positivity) hn _

omit [NeZero n] in
/-- With two labels present, some label other than `m` is present. -/
lemma two_labels (c : Config n) (h2 : 2 ≤ #{k | 0 < size n k c}) (m : Fin n) :
    ∃ j, j ≠ m ∧ 0 < size n j c := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  by_cases ham : a = m
  · exact ⟨b, fun h => hab (ham.trans h.symm), (mem_filter.1 hb).2⟩
  · exact ⟨a, ham, (mem_filter.1 ha).2⟩

omit [NeZero n] in
lemma pair_le (c : Config n) {i j : Fin n} (hij : i ≠ j) : (size n i c : ℝ) + size n j c ≤ n := by
  calc (size n i c : ℝ) + size n j c = ∑ k ∈ {i, j}, (size n k c : ℝ) := (sum_pair (f := fun k => (size n k c : ℝ)) hij).symm
    _ ≤ ∑ k, (size n k c : ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = n := TwoChoices.sum_size n c

omit [NeZero q] in
/-- **The case `S > 3/4`.** The row of the largest label in the double sum gives `dsum/(2n) ≥ 3/16`. -/
lemma big_case (hq : 2 ≤ q) (c : Config n) (h2 : 2 ≤ #{k | 0 < size n k c})
    (hS : 3 / 4 < ssum n q c) : 3 / 16 ≤ dsum n q c / (2 * n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hq1 : q - 1 ≠ 0 := by omega
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun k => size n k c) univ_nonempty
  have hD : ∑ j, (size n m c : ℝ) * size n j c * (log (size n m c) - log (size n j c))
      * (((size n m c : ℝ) / n) ^ (q - 1) - ((size n j c : ℝ) / n) ^ (q - 1)) ≤ dsum n q c :=
    single_le_sum (f := fun i => ∑ j, (size n i c : ℝ) * size n j c * (log (size n i c) - log (size n j c))
      * (((size n i c : ℝ) / n) ^ (q - 1) - ((size n j c : ℝ) / n) ^ (q - 1)))
      (fun i _ => sum_nonneg fun j _ => double_term_nonneg (by positivity) (by positivity) hn _) (mem_univ m)
  have ha1 := frac_le_one n c m
  have hSa : ssum n q c ≤ ((size n m c : ℝ) / n) ^ (q - 1) := by
    unfold ssum pk
    calc ∑ j, ((size n j c : ℝ) / n) ^ q
        = ∑ j, ((size n j c : ℝ) / n) * ((size n j c : ℝ) / n) ^ (q - 1) :=
          sum_congr rfl fun j _ => by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ ≤ ∑ j, ((size n j c : ℝ) / n) * ((size n m c : ℝ) / n) ^ (q - 1) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (by exact_mod_cast hm j (mem_univ j)) hn.le) _) (by positivity)
      _ = ((size n m c : ℝ) / n) ^ (q - 1) := by
          rw [← sum_mul, ← sum_div, TwoChoices.sum_size, div_self hn.ne', one_mul]
  set N : Fin n → ℝ := fun k => size n k c with hN
  have hN0 : ∀ k, 0 ≤ N k := fun k => by positivity
  have ha : 3 / 4 < N m / n := lt_of_lt_of_le hS (hSa.trans (pow_le_of_le_one (by positivity) ha1 hq1))
  have hNm : 3 / 4 * n < N m := by rwa [lt_div_iff₀ hn] at ha
  obtain ⟨j0, hj0m, hj0⟩ := two_labels n c h2 m
  have hgap : 1 ≤ (n : ℝ) - N m := by
    have := pair_le n c (Ne.symm hj0m)
    have : (1 : ℝ) ≤ N j0 := by simp only [hN]; exact_mod_cast hj0
    linarith
  set g : Fin n → ℝ := fun j => N m * N j / 2 - if j = m then N m * N m / 2 else 0 with hg
  have hrow : ∀ j, g j ≤ N m * N j * (log (N m) - log (N j)) * ((N m / n) ^ (q - 1) - (N j / n) ^ (q - 1)) := by
    intro j
    by_cases hjm : j = m
    · rw [hg]; simp [hjm]
    · simp only [hg, hjm, if_false, sub_zero]
      rcases (hN0 j).eq_or_lt with h0 | hjpos
      · rw [← h0]; simp
      have hjle : N j ≤ n - N m := by linarith [pair_le n c (Ne.symm hjm)]
      have hlog : 1 ≤ log (N m) - log (N j) := by
        have h3 : 3 * N j ≤ N m := by linarith
        have hl3 : 1 ≤ log 3 := by
          rw [le_log_iff_exp_le (by norm_num)]
          exact exp_one_lt_d9.le.trans (by norm_num)
        have := log_le_log (by positivity) h3
        rw [log_mul (by norm_num) hjpos.ne'] at this
        linarith
      have hw : 1 / 2 ≤ (N m / n) ^ (q - 1) - (N j / n) ^ (q - 1) := by
        have hxj : N j / n ≤ 1 / 4 := by rw [div_le_iff₀ hn]; linarith
        have := pow_le_of_le_one (by positivity) (hxj.trans (by norm_num)) hq1
        have : 3 / 4 < (N m / n) ^ (q - 1) := hS.trans_le hSa
        linarith
      have hp : 0 ≤ N m * N j := mul_nonneg (hN0 m) (hN0 j)
      calc N m * N j / 2 = N m * N j * 1 * (1 / 2) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hlog hp) hw (by norm_num)
            (mul_nonneg hp (by linarith))
  have hsum : ∑ j, g j = N m * (n - N m) / 2 := by
    rw [hg, sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _), ← sum_div, ← mul_sum]
    simp only [hN]
    rw [TwoChoices.sum_size]
    ring
  have hrowsum := (sum_le_sum fun j (_ : j ∈ univ) => hrow j).trans hD
  rw [hsum] at hrowsum
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **The case `S ≤ 3/4`.** The variances of the new counts give `∑_k Var Z_k/(2(μ_k+1)) ≥ 1/(24K^{q-2})`. -/
lemma small_case (hq : 2 ≤ q) (c : Config n) (K : ℕ) (hK : #{k | 0 < size n k c} ≤ K)
    (h2 : 2 ≤ #{k | 0 < size n k c}) (hS : ssum n q c ≤ 3 / 4) :
    1 / (24 * (K : ℝ) ^ (q - 2))
      ≤ ∑ k, (∑ v, plab n q c v k * (1 - plab n q c v k)) / (2 * (∑ v, plab n q c v k + 1)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set S := ssum n q c with hSdef
  set r := 1 - S with hr
  have hr4 : 1 / 4 ≤ r := by linarith
  set P := (univ : Finset (Fin n)).filter fun k => 0 < size n k c with hP
  set x : Fin n → ℝ := fun k => (size n k c : ℝ) / n with hx
  have hx0 : ∀ k, 0 ≤ x k := fun k => by positivity
  have hterm0 : ∀ k, 0 ≤ (∑ v, plab n q c v k * (1 - plab n q c v k)) / (2 * (∑ v, plab n q c v k + 1)) :=
    fun k => div_nonneg (sum_nonneg fun v _ => mul_nonneg (plab_mem n q c v k).1
      (sub_nonneg.2 (plab_mem n q c v k).2))
      (by have := sum_nonneg fun v (_ : v ∈ univ) => (plab_mem n q c v k).1; positivity)
  -- the per-label bound
  have hk : ∀ k ∈ P, r / 6 * (S - 2 * x k ^ q + x k ^ (q - 1))
      ≤ (∑ v, plab n q c v k * (1 - plab n q c v k)) / (2 * (∑ v, plab n q c v k + 1)) := by
    intro k hkP
    have hNk : (1 : ℝ) ≤ size n k c := by exact_mod_cast (mem_filter.1 hkP).2
    have hpk : pk n q c k = x k ^ q := rfl
    have hpS := pk_le_ssum n q c k
    have hpS1 := ssum_le_one n q c
    have hxq0 : 0 ≤ x k ^ q := by positivity
    -- per-agent bound
    have hv : ∀ v, r * (if c v = k then S - x k ^ q else x k ^ q)
        ≤ plab n q c v k * (1 - plab n q c v k) := by
      intro v
      unfold plab
      rw [hpk]
      by_cases h : c v = k
      · simp only [h, if_true]
        have e : 1 - (x k ^ q + (1 - S)) = S - x k ^ q := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      · simp only [h, if_false, add_zero]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) hxq0
    have hV := sum_le_sum fun v (_ : v ∈ univ) => hv v
    rw [← mul_sum, sum_ite, sum_const, sum_const] at hV
    have hcard : (#(univ.filter fun v => c v = k) : ℝ) = size n k c := rfl
    have hcard' : (#(univ.filter fun v => ¬ c v = k) : ℝ) = n - size n k c := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun v => c v = k)
      rw [card_univ, Fintype.card_fin] at this
      rw [← hcard]
      have h' : ((#(univ.filter fun v => c v = k) + #(univ.filter fun v => ¬ c v = k) : ℕ) : ℝ) = n := by
        exact_mod_cast this
      push_cast at h'
      linarith
    rw [nsmul_eq_mul, nsmul_eq_mul, hcard, hcard'] at hV
    -- the mean
    have hμ := sum_plab n q c k
    have hnp := n_pk n q c k
    have hw1 : x k ^ (q - 1) ≤ 1 := pow_le_one₀ (hx0 k) (frac_le_one n c k)
    have hμle : ∑ v, plab n q c v k + 1 ≤ 3 * size n k c := by
      rw [hμ, hnp]
      have : (size n k c : ℝ) * (1 - S) ≤ size n k c := by nlinarith
      have : (size n k c : ℝ) * x k ^ (q - 1) ≤ size n k c := by nlinarith
      linarith
    have hμ0 : 0 < 2 * (∑ v, plab n q c v k + 1) := by
      have := sum_nonneg fun v (_ : v ∈ univ) => (plab_mem n q c v k).1
      linarith
    set B := r * ((size n k c : ℝ) * (S - x k ^ q) + (n - size n k c) * x k ^ q) with hB
    have hB0 : 0 ≤ B := by
      have : (size n k c : ℝ) ≤ n := by have := frac_le_one n c k; rwa [div_le_one hn] at this
      exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by positivity) (by linarith))
        (mul_nonneg (by linarith) hxq0))
    have hBV : B ≤ ∑ v, plab n q c v k * (1 - plab n q c v k) := by rw [hB]; linarith
    have hBeq : B / (6 * size n k c) = r / 6 * (S - 2 * x k ^ q + x k ^ (q - 1)) := by
      rw [div_eq_iff (by positivity)]
      have e : (n : ℝ) * x k ^ q = size n k c * x k ^ (q - 1) := by rw [← hpk]; exact hnp
      rw [hB]
      linear_combination r * e
    rw [← hBeq]
    exact div_le_div₀ (le_trans hB0 hBV) hBV hμ0 (by linarith)
  -- sums over the present labels
  have hPsum1 : ∑ k ∈ P, x k = 1 := by
    rw [hP, sum_filter_of_ne fun k _ h => ?_]
    · simp only [hx]; rw [← sum_div, TwoChoices.sum_size, div_self hn.ne']
    · simp only [hx] at h
      exact Nat.pos_of_ne_zero fun h0 => h (by simp [h0])
  have hPsumq : ∑ k ∈ P, x k ^ q = S := by
    rw [hSdef, ssum, hP, sum_filter_of_ne fun k _ h => ?_]
    · rfl
    · simp only [hx] at h
      exact Nat.pos_of_ne_zero fun h0 => h (by simp [h0, NeZero.ne q])
  have hPcard : (2 : ℝ) ≤ #P := by exact_mod_cast h2
  have hKP : (#P : ℝ) ≤ K := by exact_mod_cast hK
  have hjensen : 1 / (#P : ℝ) ^ (q - 2) ≤ ∑ k ∈ P, x k ^ (q - 1) := by
    have := pow_sum_div_card_le_sum_pow (s := P) (f := x) (fun k _ => hx0 k) (q - 2)
    rw [hPsum1, one_pow, show q - 2 + 1 = q - 1 by omega] at this
    exact this
  have hKpow : 1 / (K : ℝ) ^ (q - 2) ≤ 1 / (#P : ℝ) ^ (q - 2) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hKP _)
  have hrest : ∑ k ∈ P, r / 6 * (S - 2 * x k ^ q + x k ^ (q - 1))
      = r / 6 * ((#P - 2) * S + ∑ k ∈ P, x k ^ (q - 1)) := by
    rw [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hPsumq]
    ring
  have hS0 : 0 ≤ S := sum_nonneg fun j _ => pk_nonneg n q c j
  calc 1 / (24 * (K : ℝ) ^ (q - 2)) = 1 / 24 * (1 / (K : ℝ) ^ (q - 2)) := by
        rw [one_div_mul_one_div]
    _ ≤ r / 6 * ((#P - 2) * S + ∑ k ∈ P, x k ^ (q - 1)) := by
        have h1 : 1 / 24 * (1 / (K : ℝ) ^ (q - 2)) ≤ r / 6 * (1 / (K : ℝ) ^ (q - 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h2' : 1 / (K : ℝ) ^ (q - 2) ≤ (#P - 2) * S + ∑ k ∈ P, x k ^ (q - 1) := by
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_left h2' (by linarith))
    _ = ∑ k ∈ P, r / 6 * (S - 2 * x k ^ q + x k ^ (q - 1)) := hrest.symm
    _ ≤ ∑ k ∈ P, (∑ v, plab n q c v k * (1 - plab n q c v k)) / (2 * (∑ v, plab n q c v k + 1)) :=
        sum_le_sum hk
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hterm0 k

/-- **One round of the entropy restart** (monograph eq. `ne:entropy-drift`). If at least two and at most
`K` labels are present, `𝔼 ent(N') ≥ ent(N) + 1/(24K^{q-2})`. -/
theorem entropy_step (hq : 2 ≤ q) (c : Config n) (K : ℕ) (hK : #{k | 0 < size n k c} ≤ K)
    (h2 : 2 ≤ #{k | 0 < size n k c}) :
    ent n c + 1 / (24 * (K : ℝ) ^ (q - 2)) ≤ ∫ σ, ent n (update n q c σ) ∂(sampleLaw n q) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hgap : ∀ k, (∑ v, plab n q c v k) * log (∑ v, plab n q c v k)
      + (∑ v, plab n q c v k * (1 - plab n q c v k)) / (2 * (∑ v, plab n q c v k + 1))
      ≤ ∫ σ, (size n k (update n q c σ) : ℝ) * log (size n k (update n q c σ)) ∂(sampleLaw n q) := by
    intro k
    rw [integral_size_update n q (fun m => (m : ℝ) * log m)]
    have := pb_gap univ (fun v => plab n q c v k) (fun v _ => plab_mem n q c v k) 0 le_rfl
    simpa using this
  have hint : ∫ σ, ent n (update n q c σ) ∂(sampleLaw n q)
      = ∑ k, ∫ σ, (size n k (update n q c σ) : ℝ) * log (size n k (update n q c σ)) ∂(sampleLaw n q) := by
    unfold ent
    exact integral_finsetSum _ fun k _ => Integrable.of_finite
  have hss : ssum n q c = (∑ j, (size n j c : ℝ) * ((size n j c : ℝ) / n) ^ (q - 1)) / n := by
    unfold ssum
    rw [sum_div]
    exact sum_congr rfl fun j _ => by rw [← n_pk]; field_simp
  have hmean := mean_drop univ (fun k => (size n k c : ℝ)) (fun k => ((size n k c : ℝ) / n) ^ (q - 1))
    (fun k => ∑ v, plab n q c v k) (fun k _ => by positivity) (TwoChoices.sum_size n c) hn
    (fun k _ => by rw [sum_plab, n_pk, ← hss]; ring)
    (fun k _ => sum_nonneg fun v _ => (plab_mem n q c v k).1)
  have hterm0 : 0 ≤ ∑ k, (∑ v, plab n q c v k * (1 - plab n q c v k)) / (2 * (∑ v, plab n q c v k + 1)) :=
    sum_nonneg fun k _ => div_nonneg (sum_nonneg fun v _ => mul_nonneg (plab_mem n q c v k).1
      (sub_nonneg.2 (plab_mem n q c v k).2))
      (by have := sum_nonneg fun v (_ : v ∈ univ) => (plab_mem n q c v k).1; positivity)
  have hD : 1 / (24 * (K : ℝ) ^ (q - 2)) ≤ dsum n q c / (2 * n)
      + ∑ k, (∑ v, plab n q c v k * (1 - plab n q c v k)) / (2 * (∑ v, plab n q c v k + 1)) := by
    by_cases hS : 3 / 4 < ssum n q c
    · have hb := big_case n q hq c h2 hS
      have hK1 : (1 : ℝ) ≤ (K : ℝ) ^ (q - 2) := by
        have : (2 : ℝ) ≤ K := by exact_mod_cast h2.trans hK
        exact one_le_pow₀ (by linarith)
      have : 1 / (24 * (K : ℝ) ^ (q - 2)) ≤ 1 / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    · have := small_case n q hq c K hK h2 (not_lt.1 hS)
      have : 0 ≤ dsum n q c / (2 * n) := div_nonneg (dsum_nonneg n q c) (by positivity)
      linarith
  rw [hint]
  calc ent n c + 1 / (24 * (K : ℝ) ^ (q - 2))
      ≤ ent n c + dsum n q c / (2 * n)
        + ∑ k, (∑ v, plab n q c v k * (1 - plab n q c v k)) / (2 * (∑ v, plab n q c v k + 1)) := by
        linarith
    _ ≤ ∑ k, (∑ v, plab n q c v k) * log (∑ v, plab n q c v k)
        + ∑ k, (∑ v, plab n q c v k * (1 - plab n q c v k)) / (2 * (∑ v, plab n q c v k + 1)) := by
        have : ent n c + dsum n q c / (2 * n) ≤ ∑ k, (∑ v, plab n q c v k) * log (∑ v, plab n q c v k) :=
          hmean
        linarith
    _ = ∑ k, ((∑ v, plab n q c v k) * log (∑ v, plab n q c v k)
        + (∑ v, plab n q c v k * (1 - plab n q c v k)) / (2 * (∑ v, plab n q c v k + 1))) :=
        (sum_add_distrib).symm
    _ ≤ _ := sum_le_sum fun k _ => hgap k

end ReportFacts.QSample

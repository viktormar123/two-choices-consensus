import ReportFacts.ClockTransform

/-!
# Lemma `lem:tilt`: the excess reaches the target as fast as the clock

In the discrete split of `TiltSplit.lean` the excess is a pure birth chain: at size `e < J` it gains one
holder in a round with probability `r_e = 1 - (1 - (e/n)²)^{n-J}` (some of `n - J` outsiders samples it twice),
and it stays otherwise. `exc n J k e` is the probability that this chain, started at `e`, reaches `J` within
`k` rounds (backward recursion).

The report uses the pure birth process of Section `sec:lower` in continuous time. Here its waiting time at
size `e` is geometric, `⌈E_e/λ_e⌉` with `E_e ~ Exp(1)` and `λ_e = -(n-J)·log(1-(e/n)²) ≥ (n-J)e²/n²`. So the
total waiting time is at most `(J-1) + n²/(n-J)·S_{1,J}` with the clock `S_{1,J} = ∑_{e<J} E_e/e²`, and
`excess_ge_clock` gives `ℙ(S_{1,J} ≤ u) ≤ exc n J k 1` when `n²/(n-J)·u + (J-1) ≤ k`. Lemma `lem:shortclock`
(`short_clock`) bounds the left side from below.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace ReportFacts.Tilt

/-- The probability that the excess at size `e` gains a holder in one round. -/
noncomputable def rate (n J e : ℕ) : ℝ := 1 - (1 - ((e : ℝ) / n) ^ 2) ^ (n - J)

/-- `exc n J k e`: the probability that the excess chain from `e` reaches `J` within `k` rounds. -/
noncomputable def exc (n J : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun e => if J ≤ e then 1 else 0
  | k + 1 => fun e => if J ≤ e then 1 else rate n J e * exc n J k (e + 1) + (1 - rate n J e) * exc n J k e

lemma rate_mem {n J e : ℕ} (he : e ≤ n) : 0 ≤ rate n J e ∧ rate n J e ≤ 1 := by
  have hn : (0 : ℝ) ≤ (e : ℝ) / n := by positivity
  have h1 : ((e : ℝ) / n) ^ 2 ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · rw [div_pow, div_le_one (by positivity)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast he) 2
  have h0 : 0 ≤ 1 - ((e : ℝ) / n) ^ 2 := by linarith
  have hp := pow_le_one₀ (n := n - J) h0 (by linarith [sq_nonneg ((e : ℝ) / n)])
  have hp0 := pow_nonneg h0 (n - J)
  unfold rate; constructor <;> linarith

lemma exc_mem {n J : ℕ} (hJn : J ≤ n) (k e : ℕ) : 0 ≤ exc n J k e ∧ exc n J k e ≤ 1 := by
  induction k generalizing e with
  | zero => simp only [exc]; split_ifs <;> norm_num
  | succ k ih =>
    simp only [exc]
    split_ifs with h
    · norm_num
    · obtain ⟨r0, r1⟩ := rate_mem (n := n) (J := J) (e := e) (by omega)
      obtain ⟨a0, a1⟩ := ih (e + 1)
      obtain ⟨b0, b1⟩ := ih e
      constructor <;> nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `P(X + R ≤ m) = ∑_{g ≤ m} P(X = g)·P(R ≤ m - g)` for independent counts. -/
lemma prob_add_le {X R : Ω → ℕ} (hX : Measurable X) (hR : Measurable R) (hind : IndepFun X R P) (m : ℕ) :
    P.real {ω | X ω + R ω ≤ m}
      = ∑ g ∈ range (m + 1), P.real {ω | X ω = g} * P.real {ω | R ω ≤ m - g} := by
  have hset : {ω | X ω + R ω ≤ m} = ⋃ g ∈ range (m + 1), (X ⁻¹' {g} ∩ R ⁻¹' Set.Iic (m - g)) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_Iic, mem_range, exists_prop]
    constructor
    · intro h; exact ⟨X ω, by omega, rfl, by omega⟩
    · rintro ⟨g, hg, rfl, h⟩; omega
  rw [hset, measureReal_biUnion_finset]
  · refine sum_congr rfl fun g _ => ?_
    have := hind.measure_inter_preimage_eq_mul {g} (Set.Iic (m - g)) (measurableSet_singleton g)
      measurableSet_Iic
    simp only [measureReal_def, this, ENNReal.toReal_mul]
    rfl
  · intro g _ g' _ hgg'
    refine Set.disjoint_left.2 fun ω h1 h2 => hgg' ?_
    exact h1.1.symm.trans h2.1
  · intro g _
    exact (hX (measurableSet_singleton g)).inter (hR measurableSet_Iic)

/-- The rate of the geometric waiting time at size `e`. -/
noncomputable def lam (n J e : ℕ) : ℝ := -((n - J : ℕ) : ℝ) * log (1 - ((e : ℝ) / n) ^ 2)

lemma lam_ge {n J e : ℕ} (he : e < n) : ((n - J : ℕ) : ℝ) * ((e : ℝ) / n) ^ 2 ≤ lam n J e := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le e).trans_lt he
  have h1 : ((e : ℝ) / n) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ (by exact_mod_cast he) (Nat.cast_nonneg _) (by norm_num)
  have hlog := log_le_sub_one_of_pos (show 0 < 1 - ((e : ℝ) / n) ^ 2 by linarith)
  unfold lam
  have : (0 : ℝ) ≤ ((n - J : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma exp_neg_lam {n J e : ℕ} (he : e < n) : exp (-lam n J e) = 1 - rate n J e := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le e).trans_lt he
  have h1 : ((e : ℝ) / n) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ (by exact_mod_cast he) (Nat.cast_nonneg _) (by norm_num)
  unfold lam rate
  rw [neg_mul, neg_neg, exp_nat_mul, exp_log (by linarith)]
  ring

lemma expMeasure_real_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (expMeasure 1).real (Set.Ioc a b) = exp (-a) - exp (-b) := by
  haveI := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hd : Set.Ioc a b = Set.Iic b \ Set.Iic a := by
    ext x; simp only [Set.mem_Ioc, Set.mem_diff, Set.mem_Iic, not_le]; tauto
  rw [hd, measureReal_diff (Set.Iic_subset_Iic.2 hab) measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real,
    cdf_expMeasure_eq one_pos, cdf_expMeasure_eq one_pos, if_pos (ha.trans hab), if_pos ha]
  simp only [one_mul]; ring

/-- The law of the waiting time `⌈E/λ⌉`: `P(⌈E/λ⌉ = g+1) = (1-r)^g·r` and `P(⌈E/λ⌉ = 0) = 0`, where
`e^{-λ} = 1 - r`. -/
lemma law_ceil {E : Ω → ℝ} (hE : Measurable E) (hlaw : P.map E = expMeasure 1) {lm : ℝ} (hlm : 0 < lm)
    (g : ℕ) : P.real {ω | ⌈E ω / lm⌉₊ = g + 1} = exp (-lm) ^ g * (1 - exp (-lm)) := by
  have hset : {ω | ⌈E ω / lm⌉₊ = g + 1} = E ⁻¹' Set.Ioc (g * lm) ((g + 1) * lm) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioc]
    rw [Nat.ceil_eq_iff (by omega), lt_div_iff₀ hlm, div_le_iff₀ hlm]
    push_cast
    simp
  rw [hset, ← map_measureReal_apply hE measurableSet_Ioc, hlaw,
    expMeasure_real_Ioc (by positivity) (by nlinarith)]
  rw [show -(((g : ℝ) + 1) * lm) = (g : ℝ) * (-lm) + (-lm) by ring, exp_add, ← exp_nat_mul,
    show (g : ℝ) * -lm = -(g * lm) by ring]
  ring

lemma law_ceil_zero {E : Ω → ℝ} (hE : Measurable E) (hlaw : P.map E = expMeasure 1) {lm : ℝ} (hlm : 0 < lm) :
    P.real {ω | ⌈E ω / lm⌉₊ = 0} = 0 := by
  haveI := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hset : {ω | ⌈E ω / lm⌉₊ = 0} = E ⁻¹' Set.Iic 0 := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Iic, Nat.ceil_eq_zero]
    rw [div_le_iff₀ hlm, zero_mul]
  rw [hset, ← map_measureReal_apply hE measurableSet_Iic, hlaw, ← cdf_eq_real, cdf_expMeasure_eq one_pos]
  simp

variable (n J : ℕ) (E : ℕ → Ω → ℝ)

/-- The waiting time at size `i`, and the total waiting time from size `e` to `J`. -/
noncomputable def tau (i : ℕ) (ω : Ω) : ℕ := ⌈E i ω / lam n J i⌉₊

noncomputable def tail (e : ℕ) (ω : Ω) : ℕ := ∑ i ∈ Ico e J, tau n J E i ω

variable {n J E}

lemma lam_pos {i : ℕ} (hi : 1 ≤ i) (hiJ : i < J) (hJn : J < n) : 0 < lam n J i := by
  refine lt_of_lt_of_le ?_ (lam_ge (hiJ.trans hJn))
  have : (0 : ℝ) < ((n - J : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - J by omega)
  have : (0 : ℝ) < (i : ℝ) / n := div_pos (by exact_mod_cast hi) (by exact_mod_cast (by omega : 0 < n))
  positivity

/-- **The excess beats its clock.** `P(total waiting time from e to J ≤ k) ≤ exc n J k e`. -/
theorem tail_le_exc (hJn : J < n) (hmeas : ∀ j, Measurable (E j)) (hind : iIndepFun E P)
    (hlaw : ∀ j, P.map (E j) = expMeasure 1) (k : ℕ) :
    ∀ e, 1 ≤ e → P.real {ω | tail n J E e ω ≤ k} ≤ exc n J k e := by
  have hτm : ∀ i, Measurable (tau n J E i) := fun i => ((hmeas i).div_const _).nat_ceil
  induction k with
  | zero =>
    intro e he
    simp only [exc]
    split_ifs with hJ
    · exact measureReal_le_one
    · have hsub : {ω | tail n J E e ω ≤ 0} ⊆ {ω | ⌈E e ω / lam n J e⌉₊ = 0} := by
        intro ω hω
        simp only [Set.mem_setOf_eq, tail, nonpos_iff_eq_zero, sum_eq_zero_iff] at hω ⊢
        exact hω e (mem_Ico.2 ⟨le_rfl, by omega⟩)
      refine (measureReal_mono hsub).trans (le_of_eq ?_)
      exact law_ceil_zero (hmeas e) (hlaw e) (lam_pos he (by omega) hJn)
  | succ k ih =>
    intro e he
    simp only [exc]
    split_ifs with hJ
    · exact measureReal_le_one
    push_neg at hJ
    have hlm := lam_pos he hJ hJn
    -- the split `tail e = τ_e + tail (e+1)`
    have hsplit : ∀ ω, tail n J E e ω = tau n J E e ω + tail n J E (e + 1) ω := fun ω =>
      sum_eq_sum_Ico_succ_bot hJ _
    have hRm : Measurable (tail n J E (e + 1)) := by
      unfold tail; exact Finset.measurable_sum _ fun i _ => hτm i
    have hind' : IndepFun (tau n J E e) (tail n J E (e + 1)) P := by
      have h0 := hind.indepFun_finset {e} (Ico (e + 1) J) (by simp) hmeas
      have hf : Measurable fun v : ({e} : Finset ℕ) → ℝ => ⌈v ⟨e, by simp⟩ / lam n J e⌉₊ :=
        ((measurable_pi_apply _).div_const _).nat_ceil
      have hg : Measurable fun v : (Ico (e + 1) J) → ℝ => ∑ i : (Ico (e + 1) J), ⌈v i / lam n J i⌉₊ :=
        Finset.measurable_sum _ fun i _ => ((measurable_pi_apply _).div_const _).nat_ceil
      have := h0.comp hf hg
      convert this using 1 <;> funext ω <;> simp [Function.comp, tail, tau, Finset.sum_coe_sort]
      exact (Finset.sum_attach (Ico (e + 1) J) (fun i => ⌈E i ω / lam n J i⌉₊)).symm
    set r := rate n J e
    have hr := exp_neg_lam (n := n) (J := J) (hJ.trans hJn)
    have hq : ∀ g, P.real {ω | tau n J E e ω = g}
        = if g = 0 then 0 else (1 - r) ^ (g - 1) * r := by
      intro g
      rcases g with _ | g
      · simp only [if_true]
        exact law_ceil_zero (hmeas e) (hlaw e) hlm
      · simp only [Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero g)]
        rw [show (fun ω => tau n J E e ω = g + 1) = fun ω => ⌈E e ω / lam n J e⌉₊ = g + 1 from rfl,
          law_ceil (hmeas e) (hlaw e) hlm g, hr]
        ring
    have hA : ∀ m, P.real {ω | tail n J E e ω ≤ m} = ∑ g ∈ range (m + 1),
        P.real {ω | tau n J E e ω = g} * P.real {ω | tail n J E (e + 1) ω ≤ m - g} := by
      intro m
      simp_rw [hsplit]
      exact prob_add_le (hτm e) hRm hind' m
    set B : ℕ → ℝ := fun m => P.real {ω | tail n J E (e + 1) ω ≤ m}
    have hA' : ∀ m, P.real {ω | tail n J E e ω ≤ m} = ∑ g ∈ range m, (1 - r) ^ g * r * B (m - 1 - g) := by
      intro m
      rw [hA, sum_range_succ', hq 0, if_pos rfl, zero_mul, add_zero]
      refine sum_congr rfl fun g _ => ?_
      rw [hq (g + 1), if_neg (Nat.succ_ne_zero g), Nat.add_sub_cancel]
      simp only [B]
      rw [show m - (g + 1) = m - 1 - g by omega]
    have hrec : P.real {ω | tail n J E e ω ≤ k + 1}
        = r * B k + (1 - r) * P.real {ω | tail n J E e ω ≤ k} := by
      rw [hA', hA', sum_range_succ', mul_sum]
      simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun g _ => ?_
      rw [show k - (g + 1) = k - 1 - g by omega]; ring
    rw [hrec]
    obtain ⟨r0, r1⟩ := rate_mem (n := n) (J := J) (e := e) (by omega)
    have i1 := ih (e + 1) (by omega)
    have i2 := ih e he
    nlinarith

/-- **The excess reaches `J` in time when the clock is short.** For independent `E_j ~ Exp(1)`, if
`n²/(n-J)·u + (J-1) ≤ k`, then `P(S_{1,J} ≤ u) ≤ exc n J k 1`. -/
theorem excess_ge_clock (hJ1 : 1 ≤ J) (hJn : J < n) (hmeas : ∀ j, Measurable (E j)) (hind : iIndepFun E P)
    (hlaw : ∀ j, P.map (E j) = expMeasure 1) {u : ℝ} {k : ℕ}
    (hk : (n : ℝ) ^ 2 / ((n - J : ℕ) : ℝ) * u + ((J : ℝ) - 1) ≤ k) :
    P.real {ω | clock E 1 J ω ≤ u} ≤ exc n J k 1 := by
  refine le_trans ?_ (tail_le_exc hJn hmeas hind hlaw k 1 le_rfl)
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le J).trans_lt hJn
  have hnJ : (0 : ℝ) < ((n - J : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - J by omega)
  -- the exponentials are nonnegative almost surely
  have hneg : ∀ i, P.real {ω | E i ω < 0} = 0 := by
    intro i
    haveI := isProbabilityMeasure_expMeasure (r := 1) one_pos
    have h1 : P.real {ω | E i ω < 0} ≤ P.real (E i ⁻¹' Set.Iic 0) :=
      measureReal_mono fun ω (h : E i ω < 0) => show E i ω ≤ 0 from h.le
    rw [← map_measureReal_apply (hmeas i) measurableSet_Iic, hlaw, ← cdf_eq_real,
      cdf_expMeasure_eq one_pos] at h1
    simp at h1
    exact le_antisymm h1 measureReal_nonneg
  have hsub : {ω | clock E 1 J ω ≤ u} ⊆
      {ω | tail n J E 1 ω ≤ k} ∪ ⋃ i ∈ Ico 1 J, {ω | E i ω < 0} := by
    intro ω hω
    by_cases hpos : ∀ i ∈ Ico 1 J, 0 ≤ E i ω
    · left
      simp only [Set.mem_setOf_eq, clock] at hω ⊢
      have hτ : ∀ i ∈ Ico 1 J, (tau n J E i ω : ℝ) ≤ (n : ℝ) ^ 2 / ((n - J : ℕ) : ℝ) * (E i ω / (i : ℝ) ^ 2) + 1 := by
        intro i hi
        obtain ⟨hi1, hiJ⟩ := mem_Ico.1 hi
        have hlm := lam_pos hi1 hiJ hJn
        have hlg := lam_ge (n := n) (J := J) (hiJ.trans hJn)
        have hE := hpos i hi
        have hc := Nat.ceil_lt_add_one (show 0 ≤ E i ω / lam n J i from div_nonneg hE hlm.le)
        have hi0 : (0 : ℝ) < i := by exact_mod_cast hi1
        have : E i ω / lam n J i ≤ (n : ℝ) ^ 2 / ((n - J : ℕ) : ℝ) * (E i ω / (i : ℝ) ^ 2) := by
          rw [div_le_iff₀ hlm]
          calc E i ω = (n : ℝ) ^ 2 / ((n - J : ℕ) : ℝ) * (E i ω / (i : ℝ) ^ 2)
                * (((n - J : ℕ) : ℝ) * ((i : ℝ) / n) ^ 2) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hlg (by positivity)
        unfold tau; linarith
      have hsum : ((tail n J E 1 ω : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / ((n - J : ℕ) : ℝ) * clock E 1 J ω + ((J : ℝ) - 1) := by
        unfold tail clock
        push_cast
        rw [mul_sum]
        have hcard : ((Ico 1 J).card : ℝ) ≤ (J : ℝ) - 1 := by
          rw [Nat.card_Ico]
          rw [Nat.cast_sub hJ1]; simp
        calc ∑ i ∈ Ico 1 J, (tau n J E i ω : ℝ)
            ≤ ∑ i ∈ Ico 1 J, ((n : ℝ) ^ 2 / ((n - J : ℕ) : ℝ) * (E i ω / (i : ℝ) ^ 2) + 1) := sum_le_sum hτ
          _ = ∑ i ∈ Ico 1 J, (n : ℝ) ^ 2 / ((n - J : ℕ) : ℝ) * (E i ω / (i : ℝ) ^ 2)
              + ((Ico 1 J).card : ℝ) := by rw [sum_add_distrib]; simp
          _ ≤ _ := by linarith
      have hmono : (n : ℝ) ^ 2 / ((n - J : ℕ) : ℝ) * clock E 1 J ω ≤ (n : ℝ) ^ 2 / ((n - J : ℕ) : ℝ) * u :=
        mul_le_mul_of_nonneg_left hω (by positivity)
      have : ((tail n J E 1 ω : ℕ) : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    · right
      push_neg at hpos
      obtain ⟨i, hi, hlt⟩ := hpos
      exact Set.mem_biUnion hi hlt
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have : P.real (⋃ i ∈ Ico 1 J, {ω | E i ω < 0}) ≤ ∑ i ∈ Ico 1 J, P.real {ω | E i ω < 0} :=
    measureReal_biUnion_finset_le _ _
  simp only [hneg, sum_const_zero] at this
  linarith

end ReportFacts.Tilt

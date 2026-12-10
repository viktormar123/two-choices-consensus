import ReportFacts.TiltExcess
import ReportFacts.QUpper.ShortClockQTilt

/-!
# Lemma `lem:tilt` at power `q`: the excess reaches the target as fast as the clock

This is `TiltExcess.lean` at power `q`. In the split of `TiltQSplit.lean` the excess is a pure birth chain: at
size `e < J` it gains one holder in a round with probability `r_e = 1 - (1 - (e/n)^q)^{n-J}` (some of `n - J`
outsiders samples it `q` times). `excQ q n J k e` is the probability that it reaches `J` within `k` rounds. Its
waiting time at size `e` is `⌈E_e/λ_e⌉` with `λ_e = -(n-J)·log(1-(e/n)^q) ≥ (n-J)e^q/n^q`, so the total waiting
time is at most `(J-1) + n^q/(n-J)·S^{(q)}_{1,J}` with the clock `S^{(q)}_{1,J} = ∑_{e<J} E_e/e^q`
(`clockq`). `excess_ge_clockq` gives `ℙ(S^{(q)}_{1,J} ≤ u) ≤ excQ q n J k 1` when `n^q/(n-J)·u + (J-1) ≤ k`.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace ReportFacts.TiltQ

open ReportFacts.Tilt (prob_add_le law_ceil law_ceil_zero)
open ReportFacts.QUpper (clockq)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The probability that the excess at size `e` gains a holder in one round. -/
noncomputable def rateQ (q n J e : ℕ) : ℝ := 1 - (1 - ((e : ℝ) / n) ^ q) ^ (n - J)

/-- `excQ q n J k e`: the probability that the excess chain from `e` reaches `J` within `k` rounds. -/
noncomputable def excQ (q n J : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun e => if J ≤ e then 1 else 0
  | k + 1 => fun e => if J ≤ e then 1 else rateQ q n J e * excQ q n J k (e + 1) + (1 - rateQ q n J e) * excQ q n J k e

lemma rateQ_mem {q n J e : ℕ} (he : e ≤ n) : 0 ≤ rateQ q n J e ∧ rateQ q n J e ≤ 1 := by
  have hn : (0 : ℝ) ≤ (e : ℝ) / n := by positivity
  have h1 : ((e : ℝ) / n) ^ q ≤ 1 :=
    pow_le_one₀ hn (div_le_one_of_le₀ (by exact_mod_cast he) (Nat.cast_nonneg _))
  have h0 : 0 ≤ 1 - ((e : ℝ) / n) ^ q := by linarith
  have hp := pow_le_one₀ (n := n - J) h0 (by linarith [pow_nonneg hn q])
  have hp0 := pow_nonneg h0 (n - J)
  unfold rateQ; constructor <;> linarith

lemma excQ_mem {q n J : ℕ} (hJn : J ≤ n) (k e : ℕ) : 0 ≤ excQ q n J k e ∧ excQ q n J k e ≤ 1 := by
  induction k generalizing e with
  | zero => simp only [excQ]; split_ifs <;> norm_num
  | succ k ih =>
    simp only [excQ]
    split_ifs with h
    · norm_num
    · obtain ⟨r0, r1⟩ := rateQ_mem (n := n) (J := J) (e := e) (by omega)
      obtain ⟨a0, a1⟩ := ih (e + 1)
      obtain ⟨b0, b1⟩ := ih e
      constructor <;> nlinarith

/-- The rate of the geometric waiting time at size `e`. -/
noncomputable def lamQ (q n J e : ℕ) : ℝ := -((n - J : ℕ) : ℝ) * log (1 - ((e : ℝ) / n) ^ q)

lemma lamQ_ge {q n J e : ℕ} (hq : q ≠ 0) (he : e < n) : ((n - J : ℕ) : ℝ) * ((e : ℝ) / n) ^ q ≤ lamQ q n J e := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le e).trans_lt he
  have h1 : ((e : ℝ) / n) ^ q < 1 := by
    rw [div_pow, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ (by exact_mod_cast he) (Nat.cast_nonneg _) hq
  have hlog := log_le_sub_one_of_pos (show 0 < 1 - ((e : ℝ) / n) ^ q by linarith)
  unfold lamQ
  have : (0 : ℝ) ≤ ((n - J : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma exp_neg_lamQ {q n J e : ℕ} (hq : q ≠ 0) (he : e < n) : exp (-lamQ q n J e) = 1 - rateQ q n J e := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le e).trans_lt he
  have h1 : ((e : ℝ) / n) ^ q < 1 := by
    rw [div_pow, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ (by exact_mod_cast he) (Nat.cast_nonneg _) hq
  unfold lamQ rateQ
  rw [neg_mul, neg_neg, exp_nat_mul, exp_log (by linarith)]
  ring


/-- The waiting time at size `i`, and the total waiting time from size `e` to `J`. -/
noncomputable def tauQ (q n J : ℕ) (E : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℕ := ⌈E i ω / lamQ q n J i⌉₊

noncomputable def tailQ (q n J : ℕ) (E : ℕ → Ω → ℝ) (e : ℕ) (ω : Ω) : ℕ := ∑ i ∈ Ico e J, tauQ q n J E i ω

variable {q n J : ℕ} {E : ℕ → Ω → ℝ}

lemma lamQ_pos (hq : q ≠ 0) {i : ℕ} (hi : 1 ≤ i) (hiJ : i < J) (hJn : J < n) : 0 < lamQ q n J i := by
  refine lt_of_lt_of_le ?_ (lamQ_ge hq (hiJ.trans hJn))
  have : (0 : ℝ) < ((n - J : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - J by omega)
  have : (0 : ℝ) < (i : ℝ) / n := div_pos (by exact_mod_cast hi) (by exact_mod_cast (by omega : 0 < n))
  positivity

/-- **The excess beats its clock.** `P(total waiting time from e to J ≤ k) ≤ excQ q n J k e`. -/
theorem tail_le_excQ (hq : q ≠ 0) (hJn : J < n) (hmeas : ∀ j, Measurable (E j)) (hind : iIndepFun E P)
    (hlaw : ∀ j, P.map (E j) = expMeasure 1) (k : ℕ) :
    ∀ e, 1 ≤ e → P.real {ω | tailQ q n J E e ω ≤ k} ≤ excQ q n J k e := by
  have hτm : ∀ i, Measurable (tauQ q n J E i) := fun i => ((hmeas i).div_const _).nat_ceil
  induction k with
  | zero =>
    intro e he
    simp only [excQ]
    split_ifs with hJ
    · exact measureReal_le_one
    · have hsub : {ω | tailQ q n J E e ω ≤ 0} ⊆ {ω | ⌈E e ω / lamQ q n J e⌉₊ = 0} := by
        intro ω hω
        simp only [Set.mem_setOf_eq, tailQ, nonpos_iff_eq_zero, sum_eq_zero_iff] at hω ⊢
        exact hω e (mem_Ico.2 ⟨le_rfl, by omega⟩)
      refine (measureReal_mono hsub).trans (le_of_eq ?_)
      exact law_ceil_zero (hmeas e) (hlaw e) (lamQ_pos hq he (by omega) hJn)
  | succ k ih =>
    intro e he
    simp only [excQ]
    split_ifs with hJ
    · exact measureReal_le_one
    push_neg at hJ
    have hlm := lamQ_pos hq he hJ hJn
    -- the split `tail e = τ_e + tail (e+1)`
    have hsplit : ∀ ω, tailQ q n J E e ω = tauQ q n J E e ω + tailQ q n J E (e + 1) ω := fun ω =>
      sum_eq_sum_Ico_succ_bot hJ _
    have hRm : Measurable (tailQ q n J E (e + 1)) := by
      unfold tailQ; exact Finset.measurable_sum _ fun i _ => hτm i
    have hind' : IndepFun (tauQ q n J E e) (tailQ q n J E (e + 1)) P := by
      have h0 := hind.indepFun_finset {e} (Ico (e + 1) J) (by simp) hmeas
      have hf : Measurable fun v : ({e} : Finset ℕ) → ℝ => ⌈v ⟨e, by simp⟩ / lamQ q n J e⌉₊ :=
        ((measurable_pi_apply _).div_const _).nat_ceil
      have hg : Measurable fun v : (Ico (e + 1) J) → ℝ => ∑ i : (Ico (e + 1) J), ⌈v i / lamQ q n J i⌉₊ :=
        Finset.measurable_sum _ fun i _ => ((measurable_pi_apply _).div_const _).nat_ceil
      have := h0.comp hf hg
      convert this using 1 <;> funext ω <;> simp [Function.comp, tailQ, tauQ, Finset.sum_coe_sort]
      exact (Finset.sum_attach (Ico (e + 1) J) (fun i => ⌈E i ω / lamQ q n J i⌉₊)).symm
    set r := rateQ q n J e
    have hr := exp_neg_lamQ (n := n) (J := J) hq (hJ.trans hJn)
    have hq : ∀ g, P.real {ω | tauQ q n J E e ω = g}
        = if g = 0 then 0 else (1 - r) ^ (g - 1) * r := by
      intro g
      rcases g with _ | g
      · simp only [if_true]
        exact law_ceil_zero (hmeas e) (hlaw e) hlm
      · simp only [Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero g)]
        rw [show (fun ω => tauQ q n J E e ω = g + 1) = fun ω => ⌈E e ω / lamQ q n J e⌉₊ = g + 1 from rfl,
          law_ceil (hmeas e) (hlaw e) hlm g, hr]
        ring
    have hA : ∀ m, P.real {ω | tailQ q n J E e ω ≤ m} = ∑ g ∈ range (m + 1),
        P.real {ω | tauQ q n J E e ω = g} * P.real {ω | tailQ q n J E (e + 1) ω ≤ m - g} := by
      intro m
      simp_rw [hsplit]
      exact prob_add_le (hτm e) hRm hind' m
    set B : ℕ → ℝ := fun m => P.real {ω | tailQ q n J E (e + 1) ω ≤ m}
    have hA' : ∀ m, P.real {ω | tailQ q n J E e ω ≤ m} = ∑ g ∈ range m, (1 - r) ^ g * r * B (m - 1 - g) := by
      intro m
      rw [hA, sum_range_succ', hq 0, if_pos rfl, zero_mul, add_zero]
      refine sum_congr rfl fun g _ => ?_
      rw [hq (g + 1), if_neg (Nat.succ_ne_zero g), Nat.add_sub_cancel]
      simp only [B]
      rw [show m - (g + 1) = m - 1 - g by omega]
    have hrec : P.real {ω | tailQ q n J E e ω ≤ k + 1}
        = r * B k + (1 - r) * P.real {ω | tailQ q n J E e ω ≤ k} := by
      rw [hA', hA', sum_range_succ', mul_sum]
      simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun g _ => ?_
      rw [show k - (g + 1) = k - 1 - g by omega]; ring
    rw [hrec]
    obtain ⟨r0, r1⟩ := rateQ_mem (n := n) (J := J) (e := e) (by omega)
    have i1 := ih (e + 1) (by omega)
    have i2 := ih e he
    nlinarith

/-- **The excess reaches `J` in time when the clock is short.** For independent `E_j ~ Exp(1)`, if
`n²/(n-J)·u + (J-1) ≤ k`, then `P(S_{1,J} ≤ u) ≤ excQ q n J k 1`. -/
theorem excess_ge_clockq (hq : q ≠ 0) (hJ1 : 1 ≤ J) (hJn : J < n) (hmeas : ∀ j, Measurable (E j)) (hind : iIndepFun E P)
    (hlaw : ∀ j, P.map (E j) = expMeasure 1) {u : ℝ} {k : ℕ}
    (hk : (n : ℝ) ^ q / ((n - J : ℕ) : ℝ) * u + ((J : ℝ) - 1) ≤ k) :
    P.real {ω | clockq q E 1 J ω ≤ u} ≤ excQ q n J k 1 := by
  refine le_trans ?_ (tail_le_excQ hq hJn hmeas hind hlaw k 1 le_rfl)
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
  have hsub : {ω | clockq q E 1 J ω ≤ u} ⊆
      {ω | tailQ q n J E 1 ω ≤ k} ∪ ⋃ i ∈ Ico 1 J, {ω | E i ω < 0} := by
    intro ω hω
    by_cases hpos : ∀ i ∈ Ico 1 J, 0 ≤ E i ω
    · left
      simp only [Set.mem_setOf_eq, clock] at hω ⊢
      have hτ : ∀ i ∈ Ico 1 J, (tauQ q n J E i ω : ℝ) ≤ (n : ℝ) ^ q / ((n - J : ℕ) : ℝ) * (E i ω / (i : ℝ) ^ q) + 1 := by
        intro i hi
        obtain ⟨hi1, hiJ⟩ := mem_Ico.1 hi
        have hlm := lamQ_pos hq hi1 hiJ hJn
        have hlg := lamQ_ge (n := n) (J := J) hq (hiJ.trans hJn)
        have hE := hpos i hi
        have hc := Nat.ceil_lt_add_one (show 0 ≤ E i ω / lamQ q n J i from div_nonneg hE hlm.le)
        have hi0 : (0 : ℝ) < i := by exact_mod_cast hi1
        have : E i ω / lamQ q n J i ≤ (n : ℝ) ^ q / ((n - J : ℕ) : ℝ) * (E i ω / (i : ℝ) ^ q) := by
          rw [div_le_iff₀ hlm]
          calc E i ω = (n : ℝ) ^ q / ((n - J : ℕ) : ℝ) * (E i ω / (i : ℝ) ^ q)
                * (((n - J : ℕ) : ℝ) * ((i : ℝ) / n) ^ q) := by rw [div_pow]; field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hlg (by positivity)
        unfold tauQ; linarith
      have hsum : ((tailQ q n J E 1 ω : ℕ) : ℝ) ≤ (n : ℝ) ^ q / ((n - J : ℕ) : ℝ) * clockq q E 1 J ω + ((J : ℝ) - 1) := by
        unfold tailQ clockq
        push_cast
        rw [mul_sum]
        have hcard : ((Ico 1 J).card : ℝ) ≤ (J : ℝ) - 1 := by
          rw [Nat.card_Ico]
          rw [Nat.cast_sub hJ1]; simp
        calc ∑ i ∈ Ico 1 J, (tauQ q n J E i ω : ℝ)
            ≤ ∑ i ∈ Ico 1 J, ((n : ℝ) ^ q / ((n - J : ℕ) : ℝ) * (E i ω / (i : ℝ) ^ q) + 1) := sum_le_sum hτ
          _ = ∑ i ∈ Ico 1 J, (n : ℝ) ^ q / ((n - J : ℕ) : ℝ) * (E i ω / (i : ℝ) ^ q)
              + ((Ico 1 J).card : ℝ) := by rw [sum_add_distrib]; simp
          _ ≤ _ := by linarith
      have hmono : (n : ℝ) ^ q / ((n - J : ℕ) : ℝ) * clockq q E 1 J ω ≤ (n : ℝ) ^ q / ((n - J : ℕ) : ℝ) * u :=
        mul_le_mul_of_nonneg_left hω (by positivity)
      have : ((tailQ q n J E 1 ω : ℕ) : ℝ) ≤ (k : ℝ) := by linarith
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

end ReportFacts.TiltQ

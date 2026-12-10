import ReportFacts.WitnessStep
import ReportFacts.QUpper.EntropyDrop

/-!
# Lemma `lem:witness` for the `q`-sample chain, the one-round inequality

For a configuration `c`, the collision statistic is `qcoll c = n⁻¹∑_k N_k(c)^q`, so that the chance
`S = ∑_k (N_k/n)^q` that one agent sees a unanimous sample is `qcoll c / n^{q-1}`. In one round, agent `v`
adopts label `i` with probability `(N_i/n)^q` if `c v ≠ i`, and `1 - S + (N_i/n)^q` if `c v = i`.

The scalar kernel `𝒦_d` sends `j` to `Bin(n-j, (j/n)^q) + Bin(j, 1 - d/n^{q-1} + (j/n)^q)`. Here
`kernelExpQ d h j = 𝔼[h(𝒦_d(j))]`, written with `bexp`.

`avoidQ` is the backward recursion `h_H = 1_{[0,J)}`, `h_t = 1_{[0,J)}·𝒦_{d_t} h_{t+1}`. `step_prod_le_q` is the
one-round inequality: if every group is below `J` and `qcoll c ≤ d_t`, then
`𝔼[∏_{i∈I} h_{t+1}(N_i after one round)] ≤ ∏_{i∈I} h_t(N_i(c))`.

The proofs are those of `WitnessStep.lean` with the per-agent law taken from `real_lab`.
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts.QSample

variable (n q : ℕ) [NeZero n] [NeZero q]

/-- The collision statistic `n⁻¹∑_k N_k^q`. -/
noncomputable def qcoll (c : Config n) : ℝ := (∑ k, (size n k c : ℝ) ^ q) / n

lemma ssum_eq_qcoll (c : Config n) : ssum n q c = qcoll n q c / (n : ℝ) ^ (q - 1) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := NeZero.ne q; omega⟩
  unfold ssum pk qcoll
  rw [hr, Nat.add_sub_cancel, div_div, ← pow_succ', Finset.sum_div]
  simp only [div_pow]

omit [NeZero n] in
lemma count_lab (c : Config n) (σ : Samples n q) (i : Fin n) :
    count (lab n q c) σ i = size n i (update n q c σ) := rfl

/-- The scalar kernel: `kernelExpQ d h j = 𝔼[h(Bin(n-j, (j/n)^q) + Bin(j, 1 - d/n^{q-1} + (j/n)^q))]`. -/
noncomputable def kernelExpQ (d : ℝ) (h : ℕ → ℝ) (j : ℕ) : ℝ :=
  bexp (List.replicate (n - j) (((j : ℝ) / n) ^ q)
    ++ List.replicate j (1 - d / (n : ℝ) ^ (q - 1) + ((j : ℝ) / n) ^ q)) h

/-- Standing hypotheses on the schedule value `d` and the target `J`: `d ≤ n^{q-1}`, `(J-1)^q ≤ n·d`, `J ≤ n`. -/
structure AdmissibleQ (J : ℕ) (d : ℝ) : Prop where
  d_le : d ≤ (n : ℝ) ^ (q - 1)
  J_pow : ((J : ℝ) - 1) ^ q ≤ n * d
  J_le : J ≤ n

variable {n q}

omit [NeZero q] in
lemma AdmissibleQ.p_mem {J : ℕ} {d : ℝ} (hA : AdmissibleQ n q J d) {j : ℕ} (hj : j < J) :
    0 ≤ ((j : ℝ) / n) ^ q ∧ ((j : ℝ) / n) ^ q ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast (hj.le.trans hA.J_le)
  exact ⟨by positivity, pow_le_one₀ (by positivity) ((div_le_one hn).2 hjn)⟩

omit [NeZero q] in
lemma AdmissibleQ.dn_le {J : ℕ} {d : ℝ} (hA : AdmissibleQ n q J d) : d / (n : ℝ) ^ (q - 1) ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  rw [div_le_one (by positivity)]; exact hA.d_le

lemma AdmissibleQ.q_mem {J : ℕ} {d : ℝ} (hA : AdmissibleQ n q J d) {j : ℕ} (hj : j < J) :
    0 ≤ 1 - d / (n : ℝ) ^ (q - 1) + ((j : ℝ) / n) ^ q
      ∧ 1 - d / (n : ℝ) ^ (q - 1) + ((j : ℝ) / n) ^ q ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hdn := hA.dn_le
  refine ⟨by have := (hA.p_mem hj).1; linarith, ?_⟩
  have hj1 : (j : ℝ) ≤ J - 1 := by
    have : ((j + 1 : ℕ) : ℝ) ≤ J := by exact_mod_cast hj
    push_cast at this; linarith
  have hpow : (j : ℝ) ^ q ≤ n * d :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hj1 q).trans hA.J_pow
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := NeZero.ne q; omega⟩
  have : ((j : ℝ) / n) ^ q ≤ d / (n : ℝ) ^ (q - 1) := by
    rw [hr, Nat.add_sub_cancel, div_pow, div_le_div_iff₀ (by positivity) (by positivity), pow_succ (n : ℝ)]
    rw [hr] at hpow
    calc (j : ℝ) ^ (r + 1) * (n : ℝ) ^ r ≤ (n * d) * (n : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = d * ((n : ℝ) ^ r * n) := by ring
  linarith

lemma kernel_probs_q {J : ℕ} {d : ℝ} (hA : AdmissibleQ n q J d) {j : ℕ} (hj : j < J) :
    Probs (List.replicate (n - j) (((j : ℝ) / n) ^ q)
      ++ List.replicate j (1 - d / (n : ℝ) ^ (q - 1) + ((j : ℝ) / n) ^ q)) :=
  probs_append (probs_replicate (hA.p_mem hj).1 (hA.p_mem hj).2 _)
    (probs_replicate (hA.q_mem hj).1 (hA.q_mem hj).2 _)

/-- **The kernel is monotone in the start.** For nonincreasing `h`, `𝔼[h(𝒦_d(j+1))] ≤ 𝔼[h(𝒦_d(j))]`. -/
lemma kernelExpQ_succ_le {J : ℕ} {d : ℝ} (hA : AdmissibleQ n q J d) {h : ℕ → ℝ} (hh : Antitone h)
    {j : ℕ} (hj : j + 1 < J) : kernelExpQ n q d h (j + 1) ≤ kernelExpQ n q d h j := by
  have hjn : j + 1 ≤ n := hj.le.trans hA.J_le
  obtain ⟨a, ha⟩ : ∃ a, n - j = a + 1 := ⟨n - j - 1, by omega⟩
  have ha' : n - (j + 1) = a := by omega
  unfold kernelExpQ
  set P := ((j : ℝ) / n) ^ q
  set Q := 1 - d / (n : ℝ) ^ (q - 1) + ((j : ℝ) / n) ^ q
  have e1 : List.replicate (a + 1) P ++ List.replicate j Q
      = List.replicate a P ++ (P :: List.replicate j Q) := by
    rw [List.replicate_succ', List.append_assoc]; rfl
  rw [ha, ha', e1, List.replicate_succ]
  apply bexp_anti_prob _ _ _ hh
  · rw [← e1, ← ha]
    exact kernel_probs_q hA (by omega)
  · rw [← List.replicate_succ, ← ha']
    exact kernel_probs_q hA hj
  · have hp : ((j : ℝ) / n) ^ q ≤ (((j + 1 : ℕ) : ℝ) / n) ^ q := by
      gcongr; exact_mod_cast Nat.le_succ j
    have hdn := hA.dn_le
    refine List.rel_append (forall₂_replicate hp a) (List.Forall₂.cons ?_ (forall₂_replicate ?_ j))
    · linarith
    · linarith

/-- The avoidance probabilities by backward recursion: `avoidQ J H d k = h_{H-k}`. -/
noncomputable def avoidQ (J H : ℕ) (d : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun j => if j < J then 1 else 0
  | k + 1 => fun j => if j < J then kernelExpQ n q (d (H - (k + 1))) (avoidQ J H d k) j else 0

variable {J H : ℕ} {d : ℕ → ℝ}

lemma avoidQ_mem (hA : ∀ t, AdmissibleQ n q J (d t)) (k j : ℕ) :
    0 ≤ avoidQ (n := n) (q := q) J H d k j ∧ avoidQ (n := n) (q := q) J H d k j ≤ 1 := by
  induction k generalizing j with
  | zero => simp only [avoidQ]; split_ifs <;> norm_num
  | succ k ih =>
    simp only [avoidQ]
    split_ifs with hj
    · exact ⟨bexp_nonneg (kernel_probs_q (hA _) hj) fun i => (ih i).1,
        bexp_le_one (kernel_probs_q (hA _) hj) fun i => (ih i).2⟩
    · norm_num

lemma avoidQ_antitone (hA : ∀ t, AdmissibleQ n q J (d t)) (k : ℕ) :
    Antitone (avoidQ (n := n) (q := q) J H d k) := by
  induction k with
  | zero =>
    refine antitone_nat_of_succ_le fun j => ?_
    simp only [avoidQ]; split_ifs with h1 h2 <;> first | omega | norm_num
  | succ k ih =>
    refine antitone_nat_of_succ_le fun j => ?_
    by_cases hj : j + 1 < J
    · simp only [avoidQ, if_pos hj, if_pos (show j < J by omega)]
      exact kernelExpQ_succ_le (hA _) ih hj
    · have h0 : avoidQ (n := n) (q := q) J H d (k + 1) (j + 1) = 0 := by simp only [avoidQ, if_neg hj]
      rw [h0]; exact (avoidQ_mem hA (k + 1) j).1

/-- **One round of Lemma `lem:witness` for the `q`-sample chain.** If every group of `c` is below `J` and
`qcoll c ≤ d`, then for any nonincreasing `g` with values in `[0,1]`,
`𝔼[∏_{i∈I} g(N_i after one round)] ≤ ∏_{i∈I} 𝔼[g(𝒦_d(N_i(c)))]`. -/
theorem step_prod_le_q {dv : ℝ} (hA : AdmissibleQ n q J dv) (c : Config n)
    (hc : ∀ i, size n i c < J) (hD : qcoll n q c ≤ dv) (I : Finset (Fin n)) {g : ℕ → ℝ}
    (hg : Antitone g) (hg0 : ∀ k, 0 ≤ g k) (hg1 : ∀ k, g k ≤ 1) :
    ∫ σ, ∏ i ∈ I, g (size n i (update n q c σ)) ∂(sampleLaw n q)
      ≤ ∏ i ∈ I, kernelExpQ n q dv g (size n i c) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hcat := categorical_le_bernoulli (tupleLaw n q) I (fun _ => g) (fun _ => hg) (fun _ => hg0)
    (fun _ => hg1) n (lab n q c) (fun _ => 0)
  simp only [zero_add, count_lab] at hcat
  refine hcat.trans (Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_)
  · exact bexp_nonneg (fun p hp => by
      obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hp; exact ⟨measureReal_nonneg, measureReal_le_one⟩) hg0
  · set j := size n i c
    have hj := hc i
    set p := ((j : ℝ) / n) ^ q
    set Q := 1 - dv / (n : ℝ) ^ (q - 1) + ((j : ℝ) / n) ^ q
    have hperm := ofFn_ite_perm (fun v => c v = i) p Q
    have hcard1 : (Finset.univ.filter fun v => c v = i).card = j := rfl
    have hcard2 : (Finset.univ.filter fun v => ¬c v = i).card = n - j := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      simp [j, TwoChoices.size]
    rw [hcard1, hcard2] at hperm
    unfold kernelExpQ
    rw [← bexp_perm hperm]
    apply bexp_anti_prob _ _ _ hg
    · exact fun r hr => by
        obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hr
        split_ifs
        · exact hA.q_mem hj
        · exact hA.p_mem hj
    · exact fun r hr => by
        obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hr; exact ⟨measureReal_nonneg, measureReal_le_one⟩
    · refine forall₂_ofFn fun v => ?_
      have hreal : (tupleLaw n q).real (lab n q c v ⁻¹' {i}) = plab n q c v i := real_lab n q c v i
      rw [hreal]
      unfold plab
      by_cases hv : c v = i
      · rw [if_pos hv, if_pos hv, ssum_eq_qcoll]
        have : qcoll n q c / (n : ℝ) ^ (q - 1) ≤ dv / (n : ℝ) ^ (q - 1) :=
          div_le_div_of_nonneg_right hD (by positivity)
        simp only [Q, pk, j] at this ⊢
        linarith
      · rw [if_neg hv, if_neg hv, add_zero]
        rfl

end ReportFacts.QSample

import ReportFacts.TwoChoices
import ReportFacts.BernoulliSum

/-!
# Lemma `lem:witness`, the one-round inequality

For a configuration `c`, the collision statistic is `D(c) = n⁻¹∑_k N_k(c)²`. In one round, agent `v` adopts
label `i` with probability `(N_i/n)²` if `c v ≠ i`, and `1 - D/n + (N_i/n)²` if `c v = i`.

The scalar kernel `𝒦_d` of the report sends `j` to `Bin(n-j, (j/n)²) + Bin(j, 1 - d/n + (j/n)²)`. Here
`kernelExp d h j = 𝔼[h(𝒦_d(j))]`, written with `bexp`.

`avoid` is the backward recursion `h_H = 1_{[0,J)}`, `h_t = 1_{[0,J)}·𝒦_{d_t} h_{t+1}`: `h_t(j)` is the probability
that the scalar chain from `j` at time `t` avoids `J` through time `H`. `step_prod_le` is the one-round inequality:
if every group is below `J` and `D(c) ≤ d_t`, then
`𝔼[∏_{i∈I} h_{t+1}(N_i after one round)] ≤ ∏_{i∈I} h_t(N_i(c))`.
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts

/-- `ofFn (ite)` is a permutation of two blocks of constants. -/
lemma ofFn_ite_perm {m : ℕ} (P : Fin m → Prop) [DecidablePred P] (p q : ℝ) :
    (List.ofFn fun v => if P v then q else p).Perm
      (List.replicate (Finset.univ.filter fun v => ¬P v).card p
        ++ List.replicate (Finset.univ.filter P).card q) := by
  rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map, ← Multiset.coe_add, Multiset.coe_replicate,
    Multiset.coe_replicate]
  conv_lhs => rw [← Multiset.filter_add_not P Finset.univ.val]
  rw [Multiset.map_add, add_comm]
  congr 1
  · have h : ∀ v ∈ Multiset.filter (fun v => ¬P v) Finset.univ.val,
        (if P v then q else p) = p := fun v hv => if_neg (Multiset.mem_filter.1 hv).2
    rw [Multiset.map_congr rfl h, Multiset.map_const', Finset.card, Finset.filter_val]
  · have h : ∀ v ∈ Multiset.filter P Finset.univ.val,
        (if P v then q else p) = q := fun v hv => if_pos (Multiset.mem_filter.1 hv).2
    rw [Multiset.map_congr rfl h, Multiset.map_const', Finset.card, Finset.filter_val]

namespace TwoChoices

variable (n : ℕ) [NeZero n]

/-- The collision statistic `D = n⁻¹∑_k N_k²`. -/
noncomputable def collision (c : Config n) : ℝ := (∑ k, (size n k c : ℝ) ^ 2) / n

/-- The label agent `v` adopts from the pair `p`. -/
def lab (c : Config n) (v : Fin n) (p : Fin n × Fin n) : Fin n :=
  if c p.1 = c p.2 then c p.1 else c v

omit [NeZero n] in
lemma count_lab (c : Config n) (σ : Samples n) (i : Fin n) :
    count (lab n c) σ i = size n i (update n c σ) := rfl

lemma pairLaw_real_filter (P : Fin n × Fin n → Prop) [DecidablePred P] :
    (pairLaw n).real {p | P p} = (Finset.univ.filter P).card / ((n : ℝ) * n) := by
  have hsing : ∀ p : Fin n × Fin n, (pairLaw n).real {p} = 1 / ((n : ℝ) * n) := by
    intro p
    rw [measureReal_def, pairLaw, uniformOn_univ, Measure.count_singleton]
    simp [ENNReal.toReal_inv]
  have hset : {p | P p} = ((Finset.univ.filter P : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
    ext p; simp
  rw [hset, ← sum_measureReal_singleton, Finset.sum_congr rfl fun p _ => hsing p, Finset.sum_const,
    nsmul_eq_mul]
  ring

omit [NeZero n] in
lemma card_both (c : Config n) (i : Fin n) :
    (Finset.univ.filter fun p : Fin n × Fin n => c p.1 = i ∧ c p.2 = i).card = size n i c ^ 2 := by
  rw [show (Finset.univ.filter fun p : Fin n × Fin n => c p.1 = i ∧ c p.2 = i)
      = (Finset.univ.filter fun v => c v = i) ×ˢ (Finset.univ.filter fun v => c v = i) by
    ext p; simp, Finset.card_product, sq]
  rfl

omit [NeZero n] in
lemma card_agree (c : Config n) :
    (Finset.univ.filter fun p : Fin n × Fin n => c p.1 = c p.2).card = ∑ k, size n k c ^ 2 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n => c p.1) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← card_both, Finset.filter_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1 ▸ h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩

/-- Outsiders join `i` with probability `(N_i/n)²`. -/
lemma lab_prob_out (c : Config n) (v i : Fin n) (hv : c v ≠ i) :
    (pairLaw n).real (lab n c v ⁻¹' {i}) = ((size n i c : ℝ) / n) ^ 2 := by
  have hset : lab n c v ⁻¹' {i} = {p | c p.1 = i ∧ c p.2 = i} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, lab, Set.mem_setOf_eq]
    split_ifs with h
    · exact ⟨fun h1 => ⟨h1, h ▸ h1⟩, fun h1 => h1.1⟩
    · exact ⟨fun h1 => absurd h1 hv, fun h1 => absurd (h1.1.trans h1.2.symm) h⟩
  rw [hset, pairLaw_real_filter, card_both]
  push_cast
  ring

/-- Holders stay with probability `1 - D/n + (N_i/n)²`. -/
lemma lab_prob_in (c : Config n) (v i : Fin n) (hv : c v = i) :
    (pairLaw n).real (lab n c v ⁻¹' {i}) = 1 - collision n c / n + ((size n i c : ℝ) / n) ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hset : lab n c v ⁻¹' {i}
      = {p | ¬ c p.1 = c p.2 ∨ (c p.1 = i ∧ c p.2 = i)} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, lab, Set.mem_setOf_eq]
    split_ifs with h
    · exact ⟨fun h1 => Or.inr ⟨h1, h ▸ h1⟩, fun h1 => h1.elim (fun h2 => absurd h h2) fun h2 => h2.1⟩
    · exact ⟨fun _ => Or.inl h, fun _ => hv⟩
  have hcard : (Finset.univ.filter fun p : Fin n × Fin n => ¬ c p.1 = c p.2 ∨ (c p.1 = i ∧ c p.2 = i)).card
      = n * n - ∑ k, size n k c ^ 2 + size n i c ^ 2 := by
    have hdisj : (Finset.univ.filter fun p : Fin n × Fin n => ¬ c p.1 = c p.2 ∨ (c p.1 = i ∧ c p.2 = i))
        = (Finset.univ.filter fun p : Fin n × Fin n => ¬ c p.1 = c p.2)
          ∪ (Finset.univ.filter fun p : Fin n × Fin n => c p.1 = i ∧ c p.2 = i) := by
      ext p; simp
    rw [hdisj, Finset.card_union_of_disjoint, Finset.filter_not, Finset.card_sdiff_of_subset
      (Finset.filter_subset _ _), card_agree, card_both]
    · simp
    · rw [Finset.disjoint_filter]; rintro p _ h1 ⟨h2, h3⟩; exact h1 (h2.trans h3.symm)
  have hle : ∑ k, size n k c ^ 2 ≤ n * n := by
    rw [← card_agree]; exact (Finset.card_filter_le _ _).trans (by simp)
  rw [hset, pairLaw_real_filter, hcard, collision, Nat.cast_add, Nat.cast_sub hle]
  push_cast
  field_simp

/-- The scalar kernel: `kernelExp d h j = 𝔼[h(Bin(n-j, (j/n)²) + Bin(j, 1 - d/n + (j/n)²))]`. -/
noncomputable def kernelExp (d : ℝ) (h : ℕ → ℝ) (j : ℕ) : ℝ :=
  bexp (List.replicate (n - j) (((j : ℝ) / n) ^ 2) ++ List.replicate j (1 - d / n + ((j : ℝ) / n) ^ 2)) h

end TwoChoices

lemma forall₂_replicate {R : ℝ → ℝ → Prop} {a b : ℝ} (h : R a b) (k : ℕ) :
    List.Forall₂ R (List.replicate k a) (List.replicate k b) := by
  induction k with
  | zero => exact List.Forall₂.nil
  | succ k ih => exact List.Forall₂.cons h ih

lemma forall₂_ofFn {R : ℝ → ℝ → Prop} {m : ℕ} {f g : Fin m → ℝ} (h : ∀ v, R (f v) (g v)) :
    List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih fun v => h v.succ)

lemma probs_append {l l' : List ℝ} (h : Probs l) (h' : Probs l') : Probs (l ++ l') := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h p hp
  · exact h' p hp

lemma probs_replicate {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : ℕ) : Probs (List.replicate k p) := by
  intro q hq
  rw [List.eq_of_mem_replicate hq]
  exact ⟨h0, h1⟩

namespace TwoChoices

variable (n : ℕ) [NeZero n]

/-- Standing hypotheses on the schedule value `d` and the target `J`: `d ≤ n`, `(J-1)² ≤ n·d`, `1 ≤ J ≤ n`. -/
structure Admissible (J : ℕ) (d : ℝ) : Prop where
  d_le : d ≤ n
  J_sq : ((J : ℝ) - 1) ^ 2 ≤ n * d
  one_le : 1 ≤ J
  J_le : J ≤ n

variable {n}

lemma Admissible.p_mem {J : ℕ} {d : ℝ} (hA : Admissible n J d) {j : ℕ} (hj : j < J) :
    0 ≤ ((j : ℝ) / n) ^ 2 ∧ ((j : ℝ) / n) ^ 2 ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast (hj.le.trans hA.J_le)
  refine ⟨by positivity, ?_⟩
  rw [div_pow, div_le_one (by positivity)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hjn 2

lemma Admissible.q_mem {J : ℕ} {d : ℝ} (hA : Admissible n J d) {j : ℕ} (hj : j < J) :
    0 ≤ 1 - d / n + ((j : ℝ) / n) ^ 2 ∧ 1 - d / n + ((j : ℝ) / n) ^ 2 ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hdn : d / n ≤ 1 := by rw [div_le_one hn]; exact hA.d_le
  refine ⟨by nlinarith [sq_nonneg ((j : ℝ) / n)], ?_⟩
  have hj1 : (j : ℝ) ≤ J - 1 := by
    have : j + 1 ≤ J := hj
    have : ((j + 1 : ℕ) : ℝ) ≤ J := by exact_mod_cast this
    push_cast at this; linarith
  have hsq : (j : ℝ) ^ 2 ≤ n * d :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hj1 2).trans hA.J_sq
  have : ((j : ℝ) / n) ^ 2 ≤ d / n := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hn]; nlinarith
  linarith

lemma kernel_probs {J : ℕ} {d : ℝ} (hA : Admissible n J d) {j : ℕ} (hj : j < J) :
    Probs (List.replicate (n - j) (((j : ℝ) / n) ^ 2)
      ++ List.replicate j (1 - d / n + ((j : ℝ) / n) ^ 2)) :=
  probs_append (probs_replicate (hA.p_mem hj).1 (hA.p_mem hj).2 _)
    (probs_replicate (hA.q_mem hj).1 (hA.q_mem hj).2 _)

/-- **The kernel is monotone in the start.** For nonincreasing `h`, `𝔼[h(𝒦_d(j+1))] ≤ 𝔼[h(𝒦_d(j))]`. -/
lemma kernelExp_succ_le {J : ℕ} {d : ℝ} (hA : Admissible n J d) {h : ℕ → ℝ} (hh : Antitone h)
    {j : ℕ} (hj : j + 1 < J) : kernelExp n d h (j + 1) ≤ kernelExp n d h j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hjn : j + 1 ≤ n := hj.le.trans hA.J_le
  obtain ⟨a, ha⟩ : ∃ a, n - j = a + 1 := ⟨n - j - 1, by omega⟩
  have ha' : n - (j + 1) = a := by omega
  unfold kernelExp
  set P := ((j : ℝ) / n) ^ 2
  set Q := 1 - d / n + ((j : ℝ) / n) ^ 2
  set P' := (((j + 1 : ℕ) : ℝ) / n) ^ 2
  set Q' := 1 - d / n + (((j + 1 : ℕ) : ℝ) / n) ^ 2
  have e1 : List.replicate (a + 1) P ++ List.replicate j Q = List.replicate a P ++ (P :: List.replicate j Q) := by
    rw [List.replicate_succ', List.append_assoc]; rfl
  rw [ha, ha', e1, List.replicate_succ]
  apply bexp_anti_prob _ _ _ hh
  · rw [← e1, ← ha]
    exact kernel_probs hA (by omega)
  · rw [← List.replicate_succ, ← ha']
    exact kernel_probs hA hj
  · have hp : ((j : ℝ) / n) ^ 2 ≤ (((j + 1 : ℕ) : ℝ) / n) ^ 2 := by
      gcongr; exact_mod_cast Nat.le_succ j
    have hdn : d / n ≤ 1 := by rw [div_le_one hn]; exact hA.d_le
    refine List.rel_append (forall₂_replicate hp a) (List.Forall₂.cons ?_ (forall₂_replicate ?_ j))
    · nlinarith [sq_nonneg ((j : ℝ) / n)]
    · linarith

/-- The avoidance probabilities by backward recursion: `avoid J H d k = h_{H-k}`. -/
noncomputable def avoid (J H : ℕ) (d : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun j => if j < J then 1 else 0
  | k + 1 => fun j => if j < J then kernelExp n (d (H - (k + 1))) (avoid J H d k) j else 0

variable {J H : ℕ} {d : ℕ → ℝ}

lemma avoid_mem (hA : ∀ t, Admissible n J (d t)) (k j : ℕ) :
    0 ≤ avoid (n := n) J H d k j ∧ avoid (n := n) J H d k j ≤ 1 := by
  induction k generalizing j with
  | zero => simp only [avoid]; split_ifs <;> norm_num
  | succ k ih =>
    simp only [avoid]
    split_ifs with hj
    · exact ⟨bexp_nonneg (kernel_probs (hA _) hj) fun i => (ih i).1,
        bexp_le_one (kernel_probs (hA _) hj) fun i => (ih i).2⟩
    · norm_num

lemma avoid_antitone (hA : ∀ t, Admissible n J (d t)) (k : ℕ) :
    Antitone (avoid (n := n) J H d k) := by
  induction k with
  | zero =>
    refine antitone_nat_of_succ_le fun j => ?_
    simp only [avoid]; split_ifs with h1 h2 <;> first | omega | norm_num
  | succ k ih =>
    refine antitone_nat_of_succ_le fun j => ?_
    by_cases hj : j + 1 < J
    · simp only [avoid, if_pos hj, if_pos (show j < J by omega)]
      exact kernelExp_succ_le (hA _) ih hj
    · have h0 : avoid (n := n) J H d (k + 1) (j + 1) = 0 := by simp only [avoid, if_neg hj]
      rw [h0]; exact (avoid_mem hA (k + 1) j).1

/-- **One round of Lemma `lem:witness`.** If every group of `c` is below `J` and `D(c) ≤ d`, then for any
nonincreasing `g` with values in `[0,1]`,
`𝔼[∏_{i∈I} g(N_i after one round)] ≤ ∏_{i∈I} 𝔼[g(𝒦_d(N_i(c)))]`. -/
theorem step_prod_le {J : ℕ} {dv : ℝ} (hA : Admissible n J dv) (c : Config n)
    (hc : ∀ i, size n i c < J) (hD : collision n c ≤ dv) (I : Finset (Fin n)) {g : ℕ → ℝ}
    (hg : Antitone g) (hg0 : ∀ k, 0 ≤ g k) (hg1 : ∀ k, g k ≤ 1) :
    ∫ σ, ∏ i ∈ I, g (size n i (update n c σ)) ∂(sampleLaw n)
      ≤ ∏ i ∈ I, kernelExp n dv g (size n i c) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hcat := categorical_le_bernoulli (pairLaw n) I (fun _ => g) (fun _ => hg) (fun _ => hg0)
    (fun _ => hg1) n (lab n c) (fun _ => 0)
  simp only [zero_add, count_lab] at hcat
  refine hcat.trans (Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_)
  · exact bexp_nonneg (fun p hp => by
      obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hp; exact ⟨measureReal_nonneg, measureReal_le_one⟩) hg0
  · set j := size n i c
    have hj := hc i
    set p := ((j : ℝ) / n) ^ 2
    set q := 1 - dv / n + ((j : ℝ) / n) ^ 2
    have hperm := ofFn_ite_perm (fun v => c v = i) p q
    have hcard1 : (Finset.univ.filter fun v => c v = i).card = j := rfl
    have hcard2 : (Finset.univ.filter fun v => ¬c v = i).card = n - j := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]; simp [j, size]
    rw [hcard1, hcard2] at hperm
    unfold kernelExp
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
      by_cases hv : c v = i
      · rw [if_pos hv, lab_prob_in n c v i hv]
        have : collision n c / n ≤ dv / n := div_le_div_of_nonneg_right hD hn.le
        linarith
      · rw [if_neg hv, lab_prob_out n c v i hv]

end TwoChoices

end ReportFacts

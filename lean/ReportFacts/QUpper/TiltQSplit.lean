import ReportFacts.TiltSplit
import ReportFacts.QUpper.WitnessStepQ

/-!
# Lemma `lem:tilt` at power `q`: the discrete bulk–excess split

This is `TiltSplit.lean` for the `q`-sample kernel `kernelExpQ`. Write `N = n^{q-1}`. A state is a bulk `b` and
an excess `e`, with `j = b + e < J`, and `a = d/N - (j/n)^q` is the probability that a holder leaves. One round:

* the excess gains one holder if one of `n - J` outsiders samples the excess `q` times (probability
  `(e/n)^q` each), and never loses one;
* the bulk gains the outsiders that make the other unanimous samples into `b ∪ e`, each with probability
  `((b+e)^q - e^q)/n^q`, and loses each bulk holder with probability `a`;
* each excess holder that leaves is charged to the bulk with probability `π = min(1, q·b^{q-1}/d)` and kills
  the path otherwise. The path is also killed if the bulk would go negative.

`splitQ_le_kernel` compares one round with the kernel, up to the merge error `(n-J)·(e/n)^q·pB`, and
`le_hitQ` turns this into: every subsolution of the split chain is below the hitting probability `hitQ`.
-/

open Real

namespace ReportFacts.TiltQ

open ReportFacts.Tilt (B4 B4_mono B4_add B4_mul_left B4_const n_pos)
open ReportFacts.QSample

variable (n q J : ℕ)

/-- The probability that a holder leaves in one round, `a = d/n^{q-1} - (j/n)^q`. -/
noncomputable def lvQ (d : ℝ) (j : ℕ) : ℝ := d / (n : ℝ) ^ (q - 1) - ((j : ℝ) / n) ^ q

/-- The probability `π = min(1, q·b^{q-1}/d)` that a leaving excess holder is charged to the bulk. -/
noncomputable def keepQ (d : ℝ) (b : ℕ) : ℝ := min 1 (q * (b : ℝ) ^ (q - 1) / d)

/-- The probability that one excess holder does not kill the path, `1 - a(1-π)`. -/
noncomputable def svQ (d : ℝ) (b e : ℕ) : ℝ := 1 - lvQ n q d (b + e) * (1 - keepQ q d b)

/-- The probability that an excess holder leaves and is charged, given no kill. -/
noncomputable def lvcQ (d : ℝ) (b e : ℕ) : ℝ := lvQ n q d (b + e) * keepQ q d b / svQ n q d b e

/-- The probability that an outsider samples the excess `q` times, `(e/n)^q`. -/
noncomputable def pEQ (e : ℕ) : ℝ := ((e : ℝ) / n) ^ q

/-- The probability that an outsider makes one of the other unanimous samples into `b ∪ e`. -/
noncomputable def pBQ (b e : ℕ) : ℝ := (((b : ℝ) + e) ^ q - (e : ℝ) ^ q) / (n : ℝ) ^ q

/-- **One round of the split**, on the event that the path survives: `U` excess gains (`min(1, U)` is used),
`V` bulk gains, `X` bulk losses and `Z` charged excess losses. -/
noncomputable def splitQ (d : ℝ) (f : ℕ → ℕ → ℝ) (b e : ℕ) : ℝ :=
  svQ n q d b e ^ e * B4 (List.replicate (n - J) (pEQ n q e)) (List.replicate (n - J) (pBQ n q b e))
    (List.replicate b (lvQ n q d (b + e))) (List.replicate e (lvcQ n q d b e))
    (fun u v x z => if x + z ≤ b + v then f (b + v - x - z) (e + min 1 u) else 0)

variable {n q J}

section probs

variable [NeZero n] [NeZero q] {d : ℝ} {b e : ℕ}

lemma lvQ_mem (hA : AdmissibleQ n q J d) (hj : b + e < J) :
    0 ≤ lvQ n q d (b + e) ∧ lvQ n q d (b + e) ≤ 1 := by
  obtain ⟨h0, h1⟩ := hA.q_mem hj
  unfold lvQ; constructor <;> linarith

omit [NeZero q] in
lemma dQ_nonneg (hA : AdmissibleQ n q J d) (hJ : 1 ≤ J) : 0 ≤ d := by
  have h := hA.J_pow
  have hn := n_pos (n := n)
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) - 1 := by
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  have := pow_nonneg hJ0 q
  by_contra hd; push Not at hd
  have : (n : ℝ) * d < 0 := mul_neg_of_pos_of_neg hn hd
  linarith

omit [NeZero n] [NeZero q] in
lemma keepQ_mem (hd : 0 ≤ d) : 0 ≤ keepQ q d b ∧ keepQ q d b ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (by positivity) hd), min_le_left _ _⟩

omit [NeZero q] in
lemma lvQ_le_half (hd2 : 2 * d ≤ (n : ℝ) ^ (q - 1)) (j : ℕ) : lvQ n q d j ≤ 1 / 2 := by
  have hn := n_pos (n := n)
  have : d / (n : ℝ) ^ (q - 1) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have : 0 ≤ ((j : ℝ) / n) ^ q := by positivity
  unfold lvQ; linarith

lemma svQ_pos (hA : AdmissibleQ n q J d) (hd2 : 2 * d ≤ (n : ℝ) ^ (q - 1)) (hj : b + e < J) :
    0 < svQ n q d b e := by
  have h1 := lvQ_le_half hd2 (b + e)
  obtain ⟨a0, _⟩ := lvQ_mem hA hj
  obtain ⟨k0, k1⟩ := keepQ_mem (q := q) (b := b) (dQ_nonneg hA (by omega))
  unfold svQ; nlinarith

lemma svQ_le_one (hA : AdmissibleQ n q J d) (hj : b + e < J) : svQ n q d b e ≤ 1 := by
  obtain ⟨a0, _⟩ := lvQ_mem hA hj
  obtain ⟨_, k1⟩ := keepQ_mem (q := q) (b := b) (dQ_nonneg hA (by omega))
  unfold svQ; nlinarith

lemma lvcQ_mem (hA : AdmissibleQ n q J d) (hd2 : 2 * d ≤ (n : ℝ) ^ (q - 1)) (hj : b + e < J) :
    0 ≤ lvcQ n q d b e ∧ lvcQ n q d b e ≤ 1 := by
  have hs := svQ_pos hA hd2 hj
  obtain ⟨a0, a1⟩ := lvQ_mem hA hj
  obtain ⟨k0, k1⟩ := keepQ_mem (q := q) (b := b) (dQ_nonneg hA (by omega))
  unfold lvcQ
  refine ⟨div_nonneg (mul_nonneg a0 k0) hs.le, ?_⟩
  rw [div_le_one hs]; unfold svQ; nlinarith

omit [NeZero n] [NeZero q] in
lemma pEQ_add_pBQ : pEQ n q e + pBQ n q b e = (((b + e : ℕ) : ℝ) / n) ^ q := by
  unfold pEQ pBQ; push_cast; rw [div_pow, div_pow]; ring

omit [NeZero n] [NeZero q] in
lemma pBQ_nonneg : 0 ≤ pBQ n q b e := by
  unfold pBQ
  have : (e : ℝ) ^ q ≤ ((b : ℝ) + e) ^ q :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]) q
  exact div_nonneg (by linarith) (by positivity)

omit [NeZero q] in
lemma pEQ_mem (hA : AdmissibleQ n q J d) (hj : b + e < J) : 0 ≤ pEQ n q e ∧ pEQ n q e ≤ 1 := by
  have h := (hA.p_mem hj).2
  have : pEQ n q e ≤ (((b + e : ℕ) : ℝ) / n) ^ q := by
    rw [← pEQ_add_pBQ]; have : 0 ≤ pBQ n q b e := pBQ_nonneg
    linarith
  exact ⟨by unfold pEQ; positivity, this.trans h⟩

omit [NeZero q] in
lemma pBQ_mem (hA : AdmissibleQ n q J d) (hj : b + e < J) : 0 ≤ pBQ n q b e ∧ pBQ n q b e ≤ 1 := by
  have h := (hA.p_mem hj).2
  have h0 : 0 ≤ pEQ n q e := by unfold pEQ; positivity
  have : pBQ n q b e ≤ (((b + e : ℕ) : ℝ) / n) ^ q := by rw [← pEQ_add_pBQ]; linarith
  exact ⟨pBQ_nonneg, this.trans h⟩

end probs

section compare

variable [NeZero n] [NeZero q] {d : ℝ} {b e : ℕ}

/-- **The split is below the kernel.** For nondecreasing `F` with values in `[0,1]`,
`splitQ(F(b'+e')) ≤ 𝔼 F(𝒦_d(b+e)) + (n-J)·pE·pB`. -/
theorem splitQ_le_kernel (hA : AdmissibleQ n q J d) (hd2 : 2 * d ≤ (n : ℝ) ^ (q - 1)) (hj : b + e < J)
    {F : ℕ → ℝ} (hF : Monotone F) (hF0 : ∀ k, 0 ≤ F k) (hF1 : ∀ k, F k ≤ 1) :
    splitQ n q J d (fun b' e' => F (b' + e')) b e
      ≤ kernelExpQ n q d F (b + e) + (n - J : ℕ) * (pEQ n q e * pBQ n q b e) := by
  obtain ⟨a0, a1⟩ := lvQ_mem hA hj
  obtain ⟨k0, k1⟩ := keepQ_mem (q := q) (b := b) (dQ_nonneg hA (by omega))
  have hs := svQ_pos hA hd2 hj
  obtain ⟨c0, c1⟩ := lvcQ_mem hA hd2 hj
  obtain ⟨e0, e1⟩ := pEQ_mem hA hj
  obtain ⟨b0, b1⟩ := pBQ_mem hA hj
  set a := lvQ n q d (b + e)
  set π' := keepQ q d b
  set m := n - J
  have hE : Probs (List.replicate m (pEQ n q e)) := probs_replicate e0 e1 m
  have hU : Probs (List.replicate m (pBQ n q b e)) := probs_replicate b0 b1 m
  have hX : Probs (List.replicate b a) := probs_replicate a0 a1 b
  have hZ : Probs (List.replicate e (lvcQ n q d b e)) := probs_replicate c0 c1 e
  have hZ' : Probs (List.replicate e a) := probs_replicate a0 a1 e
  have hS : Probs (List.replicate b (1 - a)) := probs_replicate (by linarith) (by linarith) b
  have hS' : Probs (List.replicate e (1 - a)) := probs_replicate (by linarith) (by linarith) e
  have step1 : splitQ n q J d (fun b' e' => F (b' + e')) b e
      ≤ svQ n q d b e ^ e * B4 (List.replicate m (pEQ n q e)) (List.replicate m (pBQ n q b e))
        (List.replicate b a) (List.replicate e (lvcQ n q d b e))
        (fun u v x z => F (v + min 1 u + (b - x) + (e - z))) := by
    unfold splitQ
    refine mul_le_mul_of_nonneg_left (B4_mono hE hU hX hZ fun u v x z hx hz => ?_) (by positivity)
    simp only [List.length_replicate] at hx hz
    split_ifs with h
    · exact le_of_eq (congrArg F (by omega))
    · exact hF0 _
  have step2 : svQ n q d b e ^ e * B4 (List.replicate m (pEQ n q e)) (List.replicate m (pBQ n q b e))
        (List.replicate b a) (List.replicate e (lvcQ n q d b e))
        (fun u v x z => F (v + min 1 u + (b - x) + (e - z)))
      ≤ B4 (List.replicate m (pEQ n q e)) (List.replicate m (pBQ n q b e))
        (List.replicate b a) (List.replicate e a) (fun u v x z => F (v + min 1 u + (b - x) + (e - z))) := by
    unfold B4
    rw [← bexp_mul_left]
    refine bexp_mono hE fun u => ?_
    rw [← bexp_mul_left]
    refine bexp_mono hU fun v => ?_
    rw [← bexp_mul_left]
    refine bexp_mono hX fun x => ?_
    have hk := bexp_kill e a π' hs (fun z => F (v + min 1 u + (b - x) + (e - z)))
    simp only [svQ, lvcQ] at hk ⊢
    rw [← hk]
    refine bexp_mono hZ' fun z => ?_
    have := pow_le_one₀ (n := z) k0 k1
    have := hF0 (v + min 1 u + (b - x) + (e - z))
    nlinarith [pow_nonneg k0 z]
  have step3 : B4 (List.replicate m (pEQ n q e)) (List.replicate m (pBQ n q b e))
        (List.replicate b a) (List.replicate e a) (fun u v x z => F (v + min 1 u + (b - x) + (e - z)))
      ≤ bexp (List.replicate m (pEQ n q e) ++ (List.replicate m (pBQ n q b e) ++
          (List.replicate b (1 - a) ++ List.replicate e (1 - a)))) F := by
    simp only [bexp_append]
    unfold B4
    refine bexp_mono hE fun u => bexp_mono hU fun v => ?_
    rw [← bexp_leave b a]
    refine bexp_mono hX fun x => ?_
    rw [← bexp_leave e a]
    refine bexp_mono hZ' fun z => ?_
    exact hF (by have := min_le_left 1 u; omega)
  have hL : Probs (List.replicate b (1 - a) ++ List.replicate e (1 - a)) := probs_append hS hS'
  have step4 := bexp_merge_rep m hL e0 b0 (by rw [pEQ_add_pBQ]; exact (hA.p_mem hj).2) hF hF0 hF1
  rw [pEQ_add_pBQ] at step4
  have step5 : bexp (List.replicate m ((((b + e : ℕ) : ℝ) / n) ^ q) ++
        (List.replicate b (1 - a) ++ List.replicate e (1 - a))) F ≤ kernelExpQ n q d F (b + e) := by
    unfold kernelExpQ
    have hrep : List.replicate (n - (b + e)) ((((b + e : ℕ) : ℝ) / n) ^ q)
        = List.replicate (J - (b + e)) ((((b + e : ℕ) : ℝ) / n) ^ q)
          ++ List.replicate m ((((b + e : ℕ) : ℝ) / n) ^ q) := by
      rw [← List.replicate_add]; congr 1; have := hA.J_le; omega
    have hq : 1 - d / (n : ℝ) ^ (q - 1) + (((b + e : ℕ) : ℝ) / n) ^ q = 1 - a := by simp only [a, lvQ]; ring
    rw [hrep, hq, List.replicate_add, List.append_assoc]
    exact bexp_append_ge (probs_replicate (hA.p_mem hj).1 (hA.p_mem hj).2 _)
      (probs_append (probs_replicate (hA.p_mem hj).1 (hA.p_mem hj).2 _) hL) hF
  linarith [step1, step2, step3, step4, step5]

lemma splitQ_mono (hA : AdmissibleQ n q J d) (hd2 : 2 * d ≤ (n : ℝ) ^ (q - 1)) (hj : b + e < J)
    {f g : ℕ → ℕ → ℝ} (h : ∀ b' e', f b' e' ≤ g b' e') : splitQ n q J d f b e ≤ splitQ n q J d g b e := by
  obtain ⟨a0, a1⟩ := lvQ_mem hA hj
  obtain ⟨c0, c1⟩ := lvcQ_mem hA hd2 hj
  obtain ⟨e0, e1⟩ := pEQ_mem hA hj
  obtain ⟨b0, b1⟩ := pBQ_mem hA hj
  have hs := svQ_pos hA hd2 hj
  unfold splitQ
  refine mul_le_mul_of_nonneg_left (B4_mono (probs_replicate e0 e1 _) (probs_replicate b0 b1 _)
    (probs_replicate a0 a1 _) (probs_replicate c0 c1 _) fun u v x z _ _ => ?_) (by positivity)
  split_ifs
  · exact h _ _
  · exact le_rfl

/-- The total surviving mass is in `[0,1]`. -/
lemma splitQ_one_mem (hA : AdmissibleQ n q J d) (hd2 : 2 * d ≤ (n : ℝ) ^ (q - 1)) (hj : b + e < J) :
    0 ≤ splitQ n q J d (fun _ _ => 1) b e ∧ splitQ n q J d (fun _ _ => 1) b e ≤ 1 := by
  obtain ⟨a0, a1⟩ := lvQ_mem hA hj
  obtain ⟨c0, c1⟩ := lvcQ_mem hA hd2 hj
  obtain ⟨e0, e1⟩ := pEQ_mem hA hj
  obtain ⟨b0, b1⟩ := pBQ_mem hA hj
  have hs := svQ_pos hA hd2 hj
  have hs1 := svQ_le_one hA hj
  have hE := probs_replicate e0 e1 (n - J)
  have hU := probs_replicate b0 b1 (n - J)
  have hX := probs_replicate a0 a1 b
  have hZ := probs_replicate c0 c1 e
  have hB0 : 0 ≤ B4 (List.replicate (n - J) (pEQ n q e)) (List.replicate (n - J) (pBQ n q b e))
      (List.replicate b (lvQ n q d (b + e))) (List.replicate e (lvcQ n q d b e))
      (fun u v x z => if x + z ≤ b + v then (1 : ℝ) else 0) := by
    have := B4_mono hE hU hX hZ (f := fun _ _ _ _ => (0 : ℝ))
      (g := fun u v x z => if x + z ≤ b + v then (1 : ℝ) else 0) fun u v x z _ _ => by split_ifs <;> norm_num
    rwa [B4_const] at this
  have hB1 : B4 (List.replicate (n - J) (pEQ n q e)) (List.replicate (n - J) (pBQ n q b e))
      (List.replicate b (lvQ n q d (b + e))) (List.replicate e (lvcQ n q d b e))
      (fun u v x z => if x + z ≤ b + v then (1 : ℝ) else 0) ≤ 1 := by
    have := B4_mono hE hU hX hZ (g := fun _ _ _ _ => (1 : ℝ))
      (f := fun u v x z => if x + z ≤ b + v then (1 : ℝ) else 0) fun u v x z _ _ => by split_ifs <;> norm_num
    rwa [B4_const] at this
  have hp0 : 0 ≤ svQ n q d b e ^ e := by positivity
  have hp1 : svQ n q d b e ^ e ≤ 1 := pow_le_one₀ hs.le hs1
  unfold splitQ
  constructor
  · exact mul_nonneg hp0 hB0
  · calc _ ≤ svQ n q d b e ^ e * 1 := mul_le_mul_of_nonneg_left hB1 hp0
      _ ≤ 1 := by linarith

omit [NeZero n] [NeZero q] in
lemma splitQ_add_const (f : ℕ → ℕ → ℝ) (c : ℝ) :
    splitQ n q J d (fun b' e' => f b' e' + c) b e
      = splitQ n q J d f b e + c * splitQ n q J d (fun _ _ => 1) b e := by
  simp only [splitQ]
  have h : (fun u v x z => if x + z ≤ b + v then f (b + v - x - z) (e + min 1 u) + c else (0 : ℝ))
      = fun u v x z => (if x + z ≤ b + v then f (b + v - x - z) (e + min 1 u) else 0)
        + c * (if x + z ≤ b + v then (1 : ℝ) else 0) := by
    funext u v x z; split_ifs <;> ring
  rw [h, B4_add, B4_mul_left]
  ring

end compare

section hit

variable [NeZero n] [NeZero q] {T : ℕ} {d : ℕ → ℝ}

/-- `hitQ t j`: the probability that the chain with kernels `𝒦_{d_s}`, at `j` at time `t`, reaches `J` by
time `T`. It is `1 - h_t(j)` with `h` the function `avoidQ` of `WitnessStepQ.lean`. -/
noncomputable def hitQ (J T : ℕ) (d : ℕ → ℝ) (t j : ℕ) : ℝ := 1 - avoidQ (n := n) (q := q) J T d (T - t) j

lemma hitQ_mem (hA : ∀ t, AdmissibleQ n q J (d t)) (t j : ℕ) :
    0 ≤ hitQ (n := n) (q := q) J T d t j ∧ hitQ (n := n) (q := q) J T d t j ≤ 1 := by
  obtain ⟨h0, h1⟩ := avoidQ_mem (n := n) (q := q) (H := T) hA (T - t) j
  unfold hitQ; constructor <;> linarith

lemma hitQ_mono (hA : ∀ t, AdmissibleQ n q J (d t)) (t : ℕ) : Monotone (hitQ (n := n) (q := q) J T d t) :=
  fun _ _ h => by unfold hitQ; linarith [avoidQ_antitone (n := n) (q := q) (H := T) hA (T - t) h]

omit [NeZero n] [NeZero q] in
lemma hitQ_of_le {t j : ℕ} (hj : J ≤ j) : hitQ (n := n) (q := q) J T d t j = 1 := by
  unfold hitQ
  rcases Nat.eq_zero_or_pos (T - t) with h | h
  · rw [h]; simp [avoidQ, show ¬ j < J by omega]
  · obtain ⟨k, hk⟩ : ∃ k, T - t = k + 1 := ⟨T - t - 1, by omega⟩
    rw [hk]; simp [avoidQ, show ¬ j < J by omega]

omit [NeZero n] [NeZero q] in
lemma hitQ_T {j : ℕ} : hitQ (n := n) (q := q) J T d T j = if J ≤ j then 1 else 0 := by
  unfold hitQ; simp only [Nat.sub_self, avoidQ]
  split_ifs <;> first | omega | norm_num

omit [NeZero n] [NeZero q] in
lemma hitQ_step {t j : ℕ} (ht : t < T) (hj : j < J) :
    hitQ (n := n) (q := q) J T d t j = kernelExpQ n q (d t) (hitQ (n := n) (q := q) J T d (t + 1)) j := by
  unfold hitQ
  have hk : T - t = (T - (t + 1)) + 1 := by omega
  rw [hk]
  simp only [avoidQ, hj, ite_true]
  rw [show T - (T - (t + 1) + 1) = t by omega]
  unfold kernelExpQ
  rw [bexp_sub, bexp_const]

/-- **Subsolutions are below `hitQ`.** If `g ≤ 1`, `g` at time `T` is below the indicator of `b + e ≥ J`, and
`g(t) ≤ splitQ(g(t+1))` while `b + e < J`, then `g(t,b,e) ≤ hitQ(t, b+e) + (T-t)·ε`, where `ε` bounds the
merge error of `splitQ_le_kernel`. -/
theorem le_hitQ (hA : ∀ t, AdmissibleQ n q J (d t)) (hd2 : ∀ t, 2 * d t ≤ (n : ℝ) ^ (q - 1))
    (g : ℕ → ℕ → ℕ → ℝ)
    (hg1 : ∀ t b e, g t b e ≤ 1) (hgT : ∀ b e, g T b e ≤ if J ≤ b + e then 1 else 0)
    (hstep : ∀ t < T, ∀ b e, b + e < J → g t b e ≤ splitQ n q J (d t) (g (t + 1)) b e)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ b e, b + e < J → ((n - J : ℕ) : ℝ) * (pEQ n q e * pBQ n q b e) ≤ ε) :
    ∀ k ≤ T, ∀ b e, g (T - k) b e ≤ hitQ (n := n) (q := q) J T d (T - k) (b + e) + k * ε := by
  intro k
  induction k with
  | zero =>
    intro _ b e
    simp only [Nat.sub_zero, hitQ_T, CharP.cast_eq_zero, zero_mul, add_zero]
    exact hgT b e
  | succ k ih =>
    intro hk b e
    set t := T - (k + 1)
    have ht1 : t + 1 = T - k := by omega
    by_cases hj : J ≤ b + e
    · rw [hitQ_of_le hj]
      have := hg1 t b e
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ε := by positivity
      linarith
    push Not at hj
    have htT : t < T := by omega
    have ih' := ih (by omega)
    rw [← ht1] at ih'
    obtain ⟨hm0, hm1⟩ := splitQ_one_mem (b := b) (e := e) (hA t) (hd2 t) hj
    calc g t b e ≤ splitQ n q J (d t) (g (t + 1)) b e := hstep t htT b e hj
      _ ≤ splitQ n q J (d t) (fun b' e' => hitQ (n := n) (q := q) J T d (t + 1) (b' + e') + k * ε) b e :=
          splitQ_mono (hA t) (hd2 t) hj fun b' e' => ih' b' e'
      _ = splitQ n q J (d t) (fun b' e' => hitQ (n := n) (q := q) J T d (t + 1) (b' + e')) b e
            + k * ε * splitQ n q J (d t) (fun _ _ => 1) b e := splitQ_add_const _ _
      _ ≤ splitQ n q J (d t) (fun b' e' => hitQ (n := n) (q := q) J T d (t + 1) (b' + e')) b e + k * ε := by
          have : (0 : ℝ) ≤ k * ε := by positivity
          nlinarith
      _ ≤ kernelExpQ n q (d t) (hitQ (n := n) (q := q) J T d (t + 1)) (b + e)
            + ((n - J : ℕ) : ℝ) * (pEQ n q e * pBQ n q b e) + k * ε := by
          have := splitQ_le_kernel (hA t) (hd2 t) hj (hitQ_mono (T := T) hA (t + 1))
            (fun k => (hitQ_mem (T := T) hA _ k).1) (fun k => (hitQ_mem (T := T) hA _ k).2)
          linarith
      _ ≤ hitQ (n := n) (q := q) J T d t (b + e) + ((k + 1 : ℕ) : ℝ) * ε := by
          rw [← hitQ_step htT hj]
          have := hε b e hj
          push_cast; linarith

end hit

end ReportFacts.TiltQ

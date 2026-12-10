import ReportFacts.TiltBexp

/-!
# Lemma `lem:tilt`: the discrete bulk–excess split

The report splits the comparison chain of Lemma `lem:witness` in continuous time. Here the split is done
round by round on the discrete chain itself. A state is a bulk `b` and an excess `e`, with `j = b + e < J`.
With `a = d/n - (j/n)²` the probability that a holder leaves (so `1 - a` is the stay probability of the
kernel `𝒦_d`), one round of the split is:

* the excess gains one holder if one of `n - J` outsiders samples the excess twice, an event of probability
  `1 - (1-(e/n)²)^{n-J}`, and never loses one;
* the bulk gains the outsiders that make a second, independent kind of sample, each with probability
  `(b² + 2be)/n²` (the cross term `2be` of the report), and loses each bulk holder with probability `a`;
* each excess holder that leaves (probability `a`) is charged to the bulk with probability
  `π = min(1, 2b/d)` and kills the path otherwise. The path is also killed if the bulk would go negative.

`split n J d f b e` is the expectation of `f(b', e')` over one such round, on the event that the path is not
killed. Since the losses of the bulk include the charged losses of the excess, `b' + e'` is at most the count
of the kernel `𝒦_d` started at `j`, except that two kinds of samples of one outsider are counted twice. This
gives `split_le_kernel`: `split(F(b'+e')) ≤ 𝔼F(𝒦_d(b+e)) + (n-J)·(e/n)²·(b²+2be)/n²` for nondecreasing `F` with
values in `[0,1]`. `le_hit` turns this into: every subsolution of the split chain is below the probability
`hit` that the kernel chain reaches `J` within the horizon.
-/

open Real

namespace ReportFacts.Tilt

open TwoChoices

/-- Four independent counts: `𝔼 f(U, V, X, Z)`. -/
noncomputable def B4 (l₁ l₂ l₃ l₄ : List ℝ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  bexp l₁ fun u => bexp l₂ fun v => bexp l₃ fun x => bexp l₄ fun z => f u v x z

section B4

variable {l₁ l₂ l₃ l₄ : List ℝ}

lemma B4_mono (h₁ : Probs l₁) (h₂ : Probs l₂) (h₃ : Probs l₃) (h₄ : Probs l₄) {f g : ℕ → ℕ → ℕ → ℕ → ℝ}
    (h : ∀ u v x z, x ≤ l₃.length → z ≤ l₄.length → f u v x z ≤ g u v x z) : B4 l₁ l₂ l₃ l₄ f ≤ B4 l₁ l₂ l₃ l₄ g :=
  bexp_mono h₁ fun u => bexp_mono h₂ fun v => bexp_mono_supp h₃ fun x hx =>
    bexp_mono_supp h₄ fun z hz => h u v x z hx hz

lemma B4_add (f g : ℕ → ℕ → ℕ → ℕ → ℝ) :
    B4 l₁ l₂ l₃ l₄ (fun u v x z => f u v x z + g u v x z) = B4 l₁ l₂ l₃ l₄ f + B4 l₁ l₂ l₃ l₄ g := by
  unfold B4
  simp only [bexp_add]

lemma B4_mul_left (c : ℝ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    B4 l₁ l₂ l₃ l₄ (fun u v x z => c * f u v x z) = c * B4 l₁ l₂ l₃ l₄ f := by
  unfold B4
  simp only [bexp_mul_left]

lemma B4_const (c : ℝ) : B4 l₁ l₂ l₃ l₄ (fun _ _ _ _ => c) = c := by
  unfold B4; simp only [bexp_const]

end B4

variable (n J : ℕ)

/-- The probability that a holder leaves in one round, `a = d/n - (j/n)²`. -/
noncomputable def lv (d : ℝ) (j : ℕ) : ℝ := d / n - ((j : ℝ) / n) ^ 2

/-- The probability `π = min(1, 2b/d)` that a leaving excess holder is charged to the bulk. -/
noncomputable def keep (d : ℝ) (b : ℕ) : ℝ := min 1 (2 * b / d)

/-- The probability that one excess holder does not kill the path, `1 - a(1-π)`. -/
noncomputable def sv (d : ℝ) (b e : ℕ) : ℝ := 1 - lv n d (b + e) * (1 - keep d b)

/-- The probability that an excess holder leaves and is charged, given no kill. -/
noncomputable def lvc (d : ℝ) (b e : ℕ) : ℝ := lv n d (b + e) * keep d b / sv n d b e

/-- The probability that an outsider samples the excess twice, `(e/n)²`. -/
noncomputable def pE (e : ℕ) : ℝ := ((e : ℝ) / n) ^ 2

/-- The probability that an outsider makes a sample of the second kind, `(b² + 2be)/n²`. -/
noncomputable def pB (b e : ℕ) : ℝ := ((b : ℝ) ^ 2 + 2 * b * e) / (n : ℝ) ^ 2

/-- **One round of the split**, on the event that the path survives: `U` excess gains (`min(1, U)` is used),
`V` bulk gains, `X` bulk losses and `Z` charged excess losses. -/
noncomputable def split (d : ℝ) (f : ℕ → ℕ → ℝ) (b e : ℕ) : ℝ :=
  sv n d b e ^ e * B4 (List.replicate (n - J) (pE n e)) (List.replicate (n - J) (pB n b e))
    (List.replicate b (lv n d (b + e))) (List.replicate e (lvc n d b e))
    (fun u v x z => if x + z ≤ b + v then f (b + v - x - z) (e + min 1 u) else 0)

variable {n J}

section probs

variable [NeZero n] {d : ℝ} {b e : ℕ}

lemma n_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n

lemma lv_mem (hA : Admissible n J d) (hj : b + e < J) : 0 ≤ lv n d (b + e) ∧ lv n d (b + e) ≤ 1 := by
  obtain ⟨h0, h1⟩ := hA.q_mem hj
  unfold lv; constructor <;> linarith

lemma d_nonneg (hA : Admissible n J d) : 0 ≤ d := by
  have h := hA.J_sq
  have hn := n_pos (n := n)
  by_contra hd; push_neg at hd
  have : (n : ℝ) * d < 0 := mul_neg_of_pos_of_neg hn hd
  nlinarith [sq_nonneg ((J : ℝ) - 1)]

lemma keep_mem (hA : Admissible n J d) : 0 ≤ keep d b ∧ keep d b ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (by positivity) (d_nonneg hA)), min_le_left _ _⟩

lemma lv_le_half (hA : Admissible n J d) (hd2 : 2 * d ≤ n) (j : ℕ) : lv n d j ≤ 1 / 2 := by
  have hn := n_pos (n := n)
  have : d / n ≤ 1 / 2 := by rw [div_le_iff₀ hn]; linarith
  unfold lv; nlinarith [sq_nonneg ((j : ℝ) / n)]

lemma sv_pos (hA : Admissible n J d) (hd2 : 2 * d ≤ n) (hj : b + e < J) : 0 < sv n d b e := by
  have h1 := lv_le_half hA hd2 (b + e)
  obtain ⟨a0, _⟩ := lv_mem hA hj
  obtain ⟨k0, k1⟩ := keep_mem (b := b) hA
  unfold sv; nlinarith

lemma sv_le_one (hA : Admissible n J d) (hj : b + e < J) : sv n d b e ≤ 1 := by
  obtain ⟨a0, _⟩ := lv_mem hA hj
  obtain ⟨_, k1⟩ := keep_mem (b := b) hA
  unfold sv; nlinarith

lemma lvc_mem (hA : Admissible n J d) (hd2 : 2 * d ≤ n) (hj : b + e < J) :
    0 ≤ lvc n d b e ∧ lvc n d b e ≤ 1 := by
  have hs := sv_pos hA hd2 hj
  obtain ⟨a0, a1⟩ := lv_mem hA hj
  obtain ⟨k0, k1⟩ := keep_mem (b := b) hA
  unfold lvc
  refine ⟨div_nonneg (mul_nonneg a0 k0) hs.le, ?_⟩
  rw [div_le_one hs]; unfold sv; nlinarith

lemma pE_add_pB : pE n e + pB n b e = (((b + e : ℕ) : ℝ) / n) ^ 2 := by
  have hn := n_pos (n := n)
  unfold pE pB; push_cast; field_simp; ring

lemma pE_mem (hA : Admissible n J d) (hj : b + e < J) : 0 ≤ pE n e ∧ pE n e ≤ 1 := by
  have h := (hA.p_mem hj).2
  have : pE n e ≤ (((b + e : ℕ) : ℝ) / n) ^ 2 := by
    rw [← pE_add_pB]; have : 0 ≤ pB n b e := by unfold pB; positivity
    linarith
  exact ⟨by unfold pE; positivity, this.trans h⟩

lemma pB_mem (hA : Admissible n J d) (hj : b + e < J) : 0 ≤ pB n b e ∧ pB n b e ≤ 1 := by
  have h := (hA.p_mem hj).2
  have h0 : 0 ≤ pE n e := by unfold pE; positivity
  have : pB n b e ≤ (((b + e : ℕ) : ℝ) / n) ^ 2 := by rw [← pE_add_pB]; linarith
  exact ⟨by unfold pB; positivity, this.trans h⟩

end probs

section compare

variable [NeZero n] {d : ℝ} {b e : ℕ}

/-- **The split is below the kernel.** For nondecreasing `F` with values in `[0,1]`,
`split(F(b'+e')) ≤ 𝔼 F(𝒦_d(b+e)) + (n-J)·pE·pB`. -/
theorem split_le_kernel (hA : Admissible n J d) (hd2 : 2 * d ≤ n) (hj : b + e < J) {F : ℕ → ℝ}
    (hF : Monotone F) (hF0 : ∀ k, 0 ≤ F k) (hF1 : ∀ k, F k ≤ 1) :
    split n J d (fun b' e' => F (b' + e')) b e
      ≤ kernelExp n d F (b + e) + (n - J : ℕ) * (pE n e * pB n b e) := by
  obtain ⟨a0, a1⟩ := lv_mem hA hj
  obtain ⟨k0, k1⟩ := keep_mem (b := b) hA
  have hs := sv_pos hA hd2 hj
  obtain ⟨c0, c1⟩ := lvc_mem hA hd2 hj
  obtain ⟨e0, e1⟩ := pE_mem hA hj
  obtain ⟨b0, b1⟩ := pB_mem hA hj
  set a := lv n d (b + e)
  set q := keep d b
  set m := n - J
  have hE : Probs (List.replicate m (pE n e)) := probs_replicate e0 e1 m
  have hU : Probs (List.replicate m (pB n b e)) := probs_replicate b0 b1 m
  have hX : Probs (List.replicate b a) := probs_replicate a0 a1 b
  have hZ : Probs (List.replicate e (lvc n d b e)) := probs_replicate c0 c1 e
  have hZ' : Probs (List.replicate e a) := probs_replicate a0 a1 e
  have hS : Probs (List.replicate b (1 - a)) := probs_replicate (by linarith) (by linarith) b
  have hS' : Probs (List.replicate e (1 - a)) := probs_replicate (by linarith) (by linarith) e
  -- Step 1: drop the kill when the bulk would go negative, and write the sum through the stayers.
  have step1 : split n J d (fun b' e' => F (b' + e')) b e
      ≤ sv n d b e ^ e * B4 (List.replicate m (pE n e)) (List.replicate m (pB n b e))
        (List.replicate b a) (List.replicate e (lvc n d b e))
        (fun u v x z => F (v + min 1 u + (b - x) + (e - z))) := by
    unfold split
    refine mul_le_mul_of_nonneg_left (B4_mono hE hU hX hZ fun u v x z hx hz => ?_) (by positivity)
    simp only [List.length_replicate] at hx hz
    split_ifs with h
    · exact le_of_eq (congrArg F (by omega))
    · exact hF0 _
  -- Step 2: undo the normalization of the charged losses, and drop the factor `π^Z ≤ 1`.
  have step2 : sv n d b e ^ e * B4 (List.replicate m (pE n e)) (List.replicate m (pB n b e))
        (List.replicate b a) (List.replicate e (lvc n d b e))
        (fun u v x z => F (v + min 1 u + (b - x) + (e - z)))
      ≤ B4 (List.replicate m (pE n e)) (List.replicate m (pB n b e))
        (List.replicate b a) (List.replicate e a) (fun u v x z => F (v + min 1 u + (b - x) + (e - z))) := by
    unfold B4
    rw [← bexp_mul_left]
    refine bexp_mono hE fun u => ?_
    rw [← bexp_mul_left]
    refine bexp_mono hU fun v => ?_
    rw [← bexp_mul_left]
    refine bexp_mono hX fun x => ?_
    have hk := bexp_kill e a q hs (fun z => F (v + min 1 u + (b - x) + (e - z)))
    simp only [sv, lvc] at hk ⊢
    rw [← hk]
    refine bexp_mono hZ' fun z => ?_
    have := pow_le_one₀ (n := z) k0 k1
    have := hF0 (v + min 1 u + (b - x) + (e - z))
    nlinarith [pow_nonneg k0 z]
  -- Step 3: leavers to stayers, `min(1,U) ≤ U`, and one sum of independent indicators.
  have step3 : B4 (List.replicate m (pE n e)) (List.replicate m (pB n b e))
        (List.replicate b a) (List.replicate e a) (fun u v x z => F (v + min 1 u + (b - x) + (e - z)))
      ≤ bexp (List.replicate m (pE n e) ++ (List.replicate m (pB n b e) ++
          (List.replicate b (1 - a) ++ List.replicate e (1 - a)))) F := by
    simp only [bexp_append]
    unfold B4
    refine bexp_mono hE fun u => bexp_mono hU fun v => ?_
    rw [← bexp_leave b a]
    refine bexp_mono hX fun x => ?_
    rw [← bexp_leave e a]
    refine bexp_mono hZ' fun z => ?_
    exact hF (by have := min_le_left 1 u; omega)
  -- Step 4: merge the two kinds of samples, and add the `J - j` other outsiders.
  have hL : Probs (List.replicate b (1 - a) ++ List.replicate e (1 - a)) := probs_append hS hS'
  have step4 := bexp_merge_rep m hL e0 b0 (by rw [pE_add_pB]; exact (hA.p_mem hj).2) hF hF0 hF1
  rw [pE_add_pB] at step4
  have step5 : bexp (List.replicate m ((((b + e : ℕ) : ℝ) / n) ^ 2) ++
        (List.replicate b (1 - a) ++ List.replicate e (1 - a))) F ≤ kernelExp n d F (b + e) := by
    unfold kernelExp
    have hrep : List.replicate (n - (b + e)) ((((b + e : ℕ) : ℝ) / n) ^ 2)
        = List.replicate (J - (b + e)) ((((b + e : ℕ) : ℝ) / n) ^ 2)
          ++ List.replicate m ((((b + e : ℕ) : ℝ) / n) ^ 2) := by
      rw [← List.replicate_add]; congr 1; have := hA.J_le; omega
    have hq : 1 - d / n + (((b + e : ℕ) : ℝ) / n) ^ 2 = 1 - a := by simp only [a, lv]; ring
    rw [hrep, hq, List.replicate_add, List.append_assoc]
    exact bexp_append_ge (probs_replicate (hA.p_mem hj).1 (hA.p_mem hj).2 _)
      (probs_append (probs_replicate (hA.p_mem hj).1 (hA.p_mem hj).2 _) hL) hF
  linarith [step1, step2, step3, step4, step5]

lemma split_mono (hA : Admissible n J d) (hd2 : 2 * d ≤ n) (hj : b + e < J) {f g : ℕ → ℕ → ℝ}
    (h : ∀ b' e', f b' e' ≤ g b' e') : split n J d f b e ≤ split n J d g b e := by
  obtain ⟨a0, a1⟩ := lv_mem hA hj
  obtain ⟨c0, c1⟩ := lvc_mem hA hd2 hj
  obtain ⟨e0, e1⟩ := pE_mem hA hj
  obtain ⟨b0, b1⟩ := pB_mem hA hj
  have hs := sv_pos hA hd2 hj
  unfold split
  refine mul_le_mul_of_nonneg_left (B4_mono (probs_replicate e0 e1 _) (probs_replicate b0 b1 _)
    (probs_replicate a0 a1 _) (probs_replicate c0 c1 _) fun u v x z _ _ => ?_) (by positivity)
  split_ifs
  · exact h _ _
  · exact le_rfl

/-- The total surviving mass is in `[0,1]`. -/
lemma split_one_mem (hA : Admissible n J d) (hd2 : 2 * d ≤ n) (hj : b + e < J) :
    0 ≤ split n J d (fun _ _ => 1) b e ∧ split n J d (fun _ _ => 1) b e ≤ 1 := by
  obtain ⟨a0, a1⟩ := lv_mem hA hj
  obtain ⟨c0, c1⟩ := lvc_mem hA hd2 hj
  obtain ⟨e0, e1⟩ := pE_mem hA hj
  obtain ⟨b0, b1⟩ := pB_mem hA hj
  have hs := sv_pos hA hd2 hj
  have hs1 := sv_le_one hA hj
  have hE := probs_replicate e0 e1 (n - J)
  have hU := probs_replicate b0 b1 (n - J)
  have hX := probs_replicate a0 a1 b
  have hZ := probs_replicate c0 c1 e
  have hB0 : 0 ≤ B4 (List.replicate (n - J) (pE n e)) (List.replicate (n - J) (pB n b e))
      (List.replicate b (lv n d (b + e))) (List.replicate e (lvc n d b e))
      (fun u v x z => if x + z ≤ b + v then (1 : ℝ) else 0) := by
    have := B4_mono hE hU hX hZ (f := fun _ _ _ _ => (0 : ℝ))
      (g := fun u v x z => if x + z ≤ b + v then (1 : ℝ) else 0) fun u v x z _ _ => by split_ifs <;> norm_num
    rwa [B4_const] at this
  have hB1 : B4 (List.replicate (n - J) (pE n e)) (List.replicate (n - J) (pB n b e))
      (List.replicate b (lv n d (b + e))) (List.replicate e (lvc n d b e))
      (fun u v x z => if x + z ≤ b + v then (1 : ℝ) else 0) ≤ 1 := by
    have := B4_mono hE hU hX hZ (g := fun _ _ _ _ => (1 : ℝ))
      (f := fun u v x z => if x + z ≤ b + v then (1 : ℝ) else 0) fun u v x z _ _ => by split_ifs <;> norm_num
    rwa [B4_const] at this
  have hp0 : 0 ≤ sv n d b e ^ e := by positivity
  have hp1 : sv n d b e ^ e ≤ 1 := pow_le_one₀ hs.le hs1
  unfold split
  constructor
  · exact mul_nonneg hp0 hB0
  · calc _ ≤ sv n d b e ^ e * 1 := mul_le_mul_of_nonneg_left hB1 hp0
      _ ≤ 1 := by linarith

lemma split_add_const (f : ℕ → ℕ → ℝ) (c : ℝ) :
    split n J d (fun b' e' => f b' e' + c) b e = split n J d f b e + c * split n J d (fun _ _ => 1) b e := by
  simp only [split]
  have h : (fun u v x z => if x + z ≤ b + v then f (b + v - x - z) (e + min 1 u) + c else (0 : ℝ))
      = fun u v x z => (if x + z ≤ b + v then f (b + v - x - z) (e + min 1 u) else 0)
        + c * (if x + z ≤ b + v then (1 : ℝ) else 0) := by
    funext u v x z; split_ifs <;> ring
  rw [h, B4_add, B4_mul_left]
  ring

end compare

section hit

variable [NeZero n] {T : ℕ} {d : ℕ → ℝ}

/-- `hit t j`: the probability that the chain with kernels `𝒦_{d_s}`, at `j` at time `t`, reaches `J` by
time `T`. It is `1 - h_t(j)` with `h` the function `avoid` of `WitnessStep.lean`. -/
noncomputable def hit (J T : ℕ) (d : ℕ → ℝ) (t j : ℕ) : ℝ := 1 - avoid (n := n) J T d (T - t) j

lemma hit_mem (hA : ∀ t, Admissible n J (d t)) (t j : ℕ) :
    0 ≤ hit (n := n) J T d t j ∧ hit (n := n) J T d t j ≤ 1 := by
  obtain ⟨h0, h1⟩ := avoid_mem (n := n) (H := T) hA (T - t) j
  unfold hit; constructor <;> linarith

lemma hit_mono (hA : ∀ t, Admissible n J (d t)) (t : ℕ) : Monotone (hit (n := n) J T d t) :=
  fun _ _ h => by unfold hit; linarith [avoid_antitone (n := n) (H := T) hA (T - t) h]

lemma hit_of_le {t j : ℕ} (hj : J ≤ j) : hit (n := n) J T d t j = 1 := by
  unfold hit
  rcases Nat.eq_zero_or_pos (T - t) with h | h
  · rw [h]; simp [avoid, show ¬ j < J by omega]
  · obtain ⟨k, hk⟩ : ∃ k, T - t = k + 1 := ⟨T - t - 1, by omega⟩
    rw [hk]; simp [avoid, show ¬ j < J by omega]

lemma hit_T {j : ℕ} : hit (n := n) J T d T j = if J ≤ j then 1 else 0 := by
  unfold hit; simp only [Nat.sub_self, avoid]
  split_ifs <;> first | omega | norm_num

lemma hit_step {t j : ℕ} (ht : t < T) (hj : j < J) :
    hit (n := n) J T d t j = kernelExp n (d t) (hit (n := n) J T d (t + 1)) j := by
  unfold hit
  have hk : T - t = (T - (t + 1)) + 1 := by omega
  rw [hk]
  simp only [avoid, if_pos hj]
  rw [show T - (T - (t + 1) + 1) = t by omega]
  unfold kernelExp
  rw [bexp_sub, bexp_const]

/-- **Subsolutions are below `hit`.** If `g ≤ 1`, `g` at time `T` is below the indicator of `b + e ≥ J`, and
`g(t) ≤ split(g(t+1))` while `b + e < J`, then `g(t,b,e) ≤ hit(t, b+e) + (T-t)·ε`, where `ε` bounds the merge
error of `split_le_kernel`. -/
theorem le_hit (hA : ∀ t, Admissible n J (d t)) (hd2 : ∀ t, 2 * d t ≤ n) (g : ℕ → ℕ → ℕ → ℝ)
    (hg1 : ∀ t b e, g t b e ≤ 1) (hgT : ∀ b e, g T b e ≤ if J ≤ b + e then 1 else 0)
    (hstep : ∀ t < T, ∀ b e, b + e < J → g t b e ≤ split n J (d t) (g (t + 1)) b e)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ b e, b + e < J → ((n - J : ℕ) : ℝ) * (pE n e * pB n b e) ≤ ε) :
    ∀ k ≤ T, ∀ b e, g (T - k) b e ≤ hit (n := n) J T d (T - k) (b + e) + k * ε := by
  intro k
  induction k with
  | zero =>
    intro _ b e
    simp only [Nat.sub_zero, hit_T, CharP.cast_eq_zero, zero_mul, add_zero]
    exact hgT b e
  | succ k ih =>
    intro hk b e
    set t := T - (k + 1)
    have ht1 : t + 1 = T - k := by omega
    by_cases hj : J ≤ b + e
    · rw [hit_of_le hj]
      have := hg1 t b e
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ε := by positivity
      linarith
    push_neg at hj
    have htT : t < T := by omega
    have ih' := ih (by omega)
    rw [← ht1] at ih'
    obtain ⟨hm0, hm1⟩ := split_one_mem (b := b) (e := e) (hA t) (hd2 t) hj
    calc g t b e ≤ split n J (d t) (g (t + 1)) b e := hstep t htT b e hj
      _ ≤ split n J (d t) (fun b' e' => hit (n := n) J T d (t + 1) (b' + e') + k * ε) b e :=
          split_mono (hA t) (hd2 t) hj fun b' e' => ih' b' e'
      _ = split n J (d t) (fun b' e' => hit (n := n) J T d (t + 1) (b' + e')) b e
            + k * ε * split n J (d t) (fun _ _ => 1) b e := split_add_const _ _
      _ ≤ split n J (d t) (fun b' e' => hit (n := n) J T d (t + 1) (b' + e')) b e + k * ε := by
          have : (0 : ℝ) ≤ k * ε := by positivity
          nlinarith
      _ ≤ kernelExp n (d t) (hit (n := n) J T d (t + 1)) (b + e) + ((n - J : ℕ) : ℝ) * (pE n e * pB n b e)
            + k * ε := by
          have := split_le_kernel (hA t) (hd2 t) hj (hit_mono (T := T) hA (t + 1))
            (fun k => (hit_mem (T := T) hA _ k).1) (fun k => (hit_mem (T := T) hA _ k).2)
          linarith
      _ ≤ hit (n := n) J T d t (b + e) + ((k + 1 : ℕ) : ℝ) * ε := by
          rw [← hit_step htT hj]
          have := hε b e hj
          push_cast; linarith

end hit

end ReportFacts.Tilt

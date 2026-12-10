import ReportFacts.WitnessStep

/-!
# Lemma `lem:tilt`: facts about sums of independent indicators

`bexp l f = 𝔼[f(X)]` for `X` a sum of independent Bernoulli variables with the probabilities in `l`
(`BernoulliSum.lean`). This file adds the facts that the discrete bulk–excess split of the proof of
Lemma `lem:tilt` (`TiltSplit.lean`) needs: linearity, the support, the mean and the second moment, Jensen's
inequality for `exp`, sums of independent counts (`bexp_append`), the event "at least one", the switch from
leavers to stayers, the normalization of a killed count, and the merge of two indicators into one.
-/

open Real

namespace ReportFacts

lemma bexp_add (l : List ℝ) (f g : ℕ → ℝ) : bexp l (fun k => f k + g k) = bexp l f + bexp l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons p l ih => simp only [bexp]; rw [ih, ih]; ring

lemma bexp_mul_left (l : List ℝ) (c : ℝ) (f : ℕ → ℝ) : bexp l (fun k => c * f k) = c * bexp l f := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih => simp only [bexp]; rw [ih, ih]; ring

lemma bexp_sub (l : List ℝ) (f g : ℕ → ℝ) : bexp l (fun k => f k - g k) = bexp l f - bexp l g := by
  have h := bexp_add l f (fun k => -1 * g k)
  rw [bexp_mul_left] at h
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  rw [h]

/-- `bexp l f` only depends on `f` on `{0, …, length l}`. -/
lemma bexp_mono_supp {l : List ℝ} (hl : Probs l) {f g : ℕ → ℝ} (h : ∀ k ≤ l.length, f k ≤ g k) :
    bexp l f ≤ bexp l g := by
  induction l generalizing f g with
  | nil => exact h 0 le_rfl
  | cons p l ih =>
    obtain ⟨hp0, hp1⟩ := hl.head
    simp only [bexp]
    have h1 := ih hl.tail (f := fun k => f (k + 1)) (g := fun k => g (k + 1))
      (fun k hk => h (k + 1) (by simp; omega))
    have h2 := ih hl.tail (fun k hk => h k (by simp; omega))
    nlinarith

lemma bexp_congr_supp {l : List ℝ} {f g : ℕ → ℝ} (h : ∀ k ≤ l.length, f k = g k) :
    bexp l f = bexp l g := by
  induction l generalizing f g with
  | nil => exact h 0 le_rfl
  | cons p l ih =>
    simp only [bexp]
    rw [ih (f := fun k => f (k + 1)) (g := fun k => g (k + 1)) (fun k hk => h (k + 1) (by simp; omega)),
      ih (fun k hk => h k (by simp; omega))]

/-- The mean: `𝔼[X] = ∑ p`. -/
lemma bexp_id (l : List ℝ) : bexp l (fun k => (k : ℝ)) = l.sum := by
  induction l with
  | nil => simp [bexp]
  | cons p l ih =>
    simp only [bexp, List.sum_cons]
    have := bexp_add l (fun k => (k : ℝ)) (fun _ => 1)
    simp only [bexp_const] at this
    push_cast
    rw [this, ih]; ring

/-- The second moment: `𝔼[X²] = (∑ p)² + ∑ p(1-p)`. -/
lemma bexp_sq (l : List ℝ) :
    bexp l (fun k => (k : ℝ) ^ 2) = l.sum ^ 2 + (l.map fun p => p * (1 - p)).sum := by
  induction l with
  | nil => simp [bexp]
  | cons p l ih =>
    simp only [bexp, List.sum_cons, List.map_cons]
    have h : bexp l (fun k => ((k + 1 : ℕ) : ℝ) ^ 2)
        = bexp l (fun k => (k : ℝ) ^ 2) + 2 * bexp l (fun k => (k : ℝ)) + 1 := by
      rw [← bexp_mul_left, ← bexp_add]
      have := bexp_add l (fun k => (k : ℝ) ^ 2 + 2 * (k : ℝ)) (fun _ => 1)
      rw [bexp_const] at this
      rw [← this]
      congr 1; funext k; push_cast; ring
    rw [h, ih, bexp_id]; ring

lemma probs_sum_nonneg {l : List ℝ} (hl : Probs l) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.sum_cons]; linarith [hl.head.1, ih hl.tail]

/-- `𝔼[X²] ≤ (∑p)² + ∑p`. -/
lemma bexp_sq_le {l : List ℝ} (hl : Probs l) :
    bexp l (fun k => (k : ℝ) ^ 2) ≤ l.sum ^ 2 + l.sum := by
  rw [bexp_sq]
  have : (l.map fun p => p * (1 - p)).sum ≤ l.sum := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons]
      have := ih hl.tail
      nlinarith [hl.head.1, hl.head.2]
  linarith

/-- `𝔼[X² - X] ≤ (∑p)²`. -/
lemma bexp_sq_sub_le {l : List ℝ} (hl : Probs l) :
    bexp l (fun k => (k : ℝ) ^ 2 - k) ≤ l.sum ^ 2 := by
  rw [bexp_sub, bexp_sq, bexp_id]
  have : (l.map fun p => p * (1 - p)).sum ≤ l.sum := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons]
      have := ih hl.tail
      nlinarith [hl.head.1, hl.head.2]
  linarith

/-- **Jensen's inequality** for `exp`: `exp(𝔼φ(X)) ≤ 𝔼 exp(φ(X))`. -/
lemma exp_bexp_le {l : List ℝ} (hl : Probs l) (φ : ℕ → ℝ) :
    exp (bexp l φ) ≤ bexp l (fun k => exp (φ k)) := by
  induction l generalizing φ with
  | nil => exact le_rfl
  | cons p l ih =>
    obtain ⟨hp0, hp1⟩ := hl.head
    simp only [bexp]
    have h1 := ih hl.tail (fun k => φ (k + 1))
    have h2 := ih hl.tail φ
    have hc := convexOn_exp.2 (Set.mem_univ (bexp l fun k => φ (k + 1))) (Set.mem_univ (bexp l φ))
      hp0 (sub_nonneg.2 hp1) (by ring)
    simp only [smul_eq_mul] at hc
    calc exp (p * bexp l (fun k => φ (k + 1)) + (1 - p) * bexp l φ)
        ≤ p * exp (bexp l fun k => φ (k + 1)) + (1 - p) * exp (bexp l φ) := hc
      _ ≤ _ := by nlinarith

/-- A sum of two independent counts: `bexp (l₁ ++ l₂) f = 𝔼 f(X₁ + X₂)`. -/
lemma bexp_append (l₁ l₂ : List ℝ) (f : ℕ → ℝ) :
    bexp (l₁ ++ l₂) f = bexp l₁ (fun a => bexp l₂ (fun b => f (a + b))) := by
  induction l₁ generalizing f with
  | nil => simp [bexp]
  | cons p l ih =>
    simp only [List.cons_append, bexp]
    rw [ih, ih]
    congr 2
    exact congrArg (bexp l) (funext fun a => congrArg (bexp l₂) (funext fun b => by congr 1; ring))

lemma bexp_replicate_zero (m : ℕ) (f : ℕ → ℝ) : bexp (List.replicate m 0) f = f 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, bexp, ih]; ring

/-- The event "at least one": `𝔼 f(min(1, X)) = (1-∏(1-p))·f(1) + ∏(1-p)·f(0)` for `m` equal probabilities. -/
lemma bexp_min_one (m : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    bexp (List.replicate m p) (fun k => f (min 1 k)) = (1 - (1 - p) ^ m) * f 1 + (1 - p) ^ m * f 0 := by
  induction m generalizing f with
  | zero => simp [bexp]
  | succ m ih =>
    simp only [List.replicate_succ, bexp]
    have h1 : bexp (List.replicate m p) (fun k => f (min 1 (k + 1))) = f 1 := by
      have : (fun k => f (min 1 (k + 1))) = fun _ => f 1 := by funext k; congr 1
      rw [this, bexp_const]
    rw [h1, ih]; ring

/-- Leavers to stayers: if each of `b` members leaves with probability `a`, the stayers are counted by
`b` indicators of probability `1-a`. -/
lemma bexp_leave (b : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    bexp (List.replicate b a) (fun x => f (b - x)) = bexp (List.replicate b (1 - a)) f := by
  induction b generalizing f with
  | zero => simp [bexp]
  | succ b ih =>
    simp only [List.replicate_succ, bexp]
    have e1 : bexp (List.replicate b a) (fun x => f (b + 1 - (x + 1))) = bexp (List.replicate b a)
        (fun x => f (b - x)) := by
      congr 1; funext x; congr 1; omega
    have e2 : bexp (List.replicate b a) (fun x => f (b + 1 - x))
        = bexp (List.replicate b a) (fun x => (fun k => f (k + 1)) (b - x)) :=
      bexp_congr_supp fun k hk => by simp at hk; simp only [show b + 1 - k = b - k + 1 by omega]
    rw [e1, e2, ih, ih (fun k => f (k + 1))]; ring

/-- A killed count, normalized. If each of `e` members leaves with probability `a` and each leaver is kept
with probability `q` (the others kill the path), then
`𝔼[q^L f(L)] = s^e·𝔼 f(Bin(e, aq/s))` with `s = 1 - a(1-q)` the probability of no kill for one member. -/
lemma bexp_kill (e : ℕ) (a q : ℝ) (hs : 0 < 1 - a * (1 - q)) (f : ℕ → ℝ) :
    bexp (List.replicate e a) (fun k => q ^ k * f k)
      = (1 - a * (1 - q)) ^ e * bexp (List.replicate e (a * q / (1 - a * (1 - q)))) f := by
  induction e generalizing f with
  | zero => simp [bexp]
  | succ e ih =>
    simp only [List.replicate_succ, bexp]
    have h1 : bexp (List.replicate e a) (fun k => q ^ (k + 1) * f (k + 1))
        = q * bexp (List.replicate e a) (fun k => q ^ k * f (k + 1)) := by
      rw [← bexp_mul_left]; congr 1; funext k; ring
    rw [h1, ih, ih]
    field_simp
    ring

/-- **Merging two indicators.** For nondecreasing `F` with values in `[0,1]`, two independent indicators
of probabilities `p₁, p₂` do at most `p₁p₂` better than one indicator of probability `p₁ + p₂`. -/
lemma bexp_merge {p₁ p₂ : ℝ} {l : List ℝ} (hl : Probs l) (h1 : 0 ≤ p₁) (h2 : 0 ≤ p₂)
    {F : ℕ → ℝ} (hF : Monotone F) (hF0 : ∀ k, 0 ≤ F k) (hF1 : ∀ k, F k ≤ 1) :
    bexp (p₁ :: p₂ :: l) F ≤ bexp ((p₁ + p₂) :: l) F + p₁ * p₂ := by
  simp only [bexp]
  have a01 : bexp l F ≤ bexp l (fun k => F (k + 1)) := bexp_mono hl fun k => hF (Nat.le_succ k)
  have a2 : bexp l (fun k => F (k + 1 + 1)) ≤ 1 := bexp_le_one hl fun k => hF1 _
  have a1 : 0 ≤ bexp l (fun k => F (k + 1)) := bexp_nonneg hl fun k => hF0 _
  nlinarith [mul_nonneg h1 h2]

lemma probs_cons {p : ℝ} {l : List ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : Probs l) : Probs (p :: l) := by
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨hp0, hp1⟩
  · exact hl q hq

/-- Merging `m` pairs of indicators: an error of at most `m·p₁p₂`. -/
lemma bexp_merge_rep (m : ℕ) {p₁ p₂ : ℝ} {l : List ℝ} (hl : Probs l) (h1 : 0 ≤ p₁) (h2 : 0 ≤ p₂)
    (h12 : p₁ + p₂ ≤ 1) {F : ℕ → ℝ} (hF : Monotone F) (hF0 : ∀ k, 0 ≤ F k) (hF1 : ∀ k, F k ≤ 1) :
    bexp (List.replicate m p₁ ++ (List.replicate m p₂ ++ l)) F
      ≤ bexp (List.replicate m (p₁ + p₂) ++ l) F + m * (p₁ * p₂) := by
  induction m generalizing F with
  | zero => simp
  | succ m ih =>
    have hperm : (List.replicate (m + 1) p₁ ++ (List.replicate (m + 1) p₂ ++ l)).Perm
        (p₁ :: p₂ :: (List.replicate m p₁ ++ (List.replicate m p₂ ++ l))) := by
      simp only [List.replicate_succ, List.cons_append]
      refine List.Perm.cons _ ?_
      exact (List.perm_middle).trans (List.Perm.refl _)
    have hP1 : Probs (List.replicate m p₁ ++ (List.replicate m p₂ ++ l)) :=
      probs_append (probs_replicate h1 (by linarith) _) (probs_append (probs_replicate h2 (by linarith) _) hl)
    rw [bexp_perm hperm]
    refine (bexp_merge hP1 h1 h2 hF hF0 hF1).trans ?_
    simp only [List.replicate_succ, List.cons_append, bexp]
    have hs : Monotone fun k => F (k + 1) := fun a b hab => hF (by omega)
    have i1 := ih hs (fun k => hF0 _) (fun k => hF1 _)
    have i2 := ih hF hF0 hF1
    push_cast
    nlinarith

/-- One more indicator can only raise `𝔼 F` for nondecreasing `F`. -/
lemma bexp_cons_ge {p : ℝ} {l : List ℝ} (hl : Probs l) (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) {F : ℕ → ℝ}
    (hF : Monotone F) : bexp l F ≤ bexp (p :: l) F := by
  simp only [bexp]
  have := bexp_mono hl fun k => hF (Nat.le_succ k)
  nlinarith

lemma bexp_append_ge {l₁ l : List ℝ} (hl₁ : Probs l₁) (hl : Probs l) {F : ℕ → ℝ} (hF : Monotone F) :
    bexp l F ≤ bexp (l₁ ++ l) F := by
  induction l₁ with
  | nil => exact le_rfl
  | cons p l₁ ih =>
    exact (ih hl₁.tail).trans (bexp_cons_ge (probs_append hl₁.tail hl) hl₁.head.1 hl₁.head.2 hF)

end ReportFacts

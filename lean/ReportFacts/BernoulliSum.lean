import Mathlib

/-!
# Sums of independent Bernoulli variables, and the one-round product inequality

* `bexp l f` is `𝔼[f(∑_v B_v)]` for independent `B_v ~ Bernoulli(p_v)`, `l = [p_1, …, p_m]`, defined by
  conditioning on the first variable. For `l = replicate (n-j) p ++ replicate j q` it is
  `𝔼[f(Bin(n-j,p) + Bin(j,q))]`.
* Monotonicity: `bexp` preserves order in `f`, and for a nonincreasing `f` it decreases when the probabilities
  increase (`bexp_anti_prob`). It is invariant under permuting the probabilities (`bexp_perm`).
* `union_bound_prod`: `∑_L μ_L ∏_{i∈I} (y_i if L = i else x_i) ≤ ∏_{i∈I} (μ_i y_i + (1-μ_i) x_i)` for a
  probability vector `μ` and `0 ≤ y ≤ x`. This is the report's union bound `∏(1-x_i) ≥ 1 - ∑ x_i`.
* `categorical_le_bernoulli`: if agents pick labels independently, then for nonincreasing `g_i` with values in
  `[0,1]`, `𝔼[∏_{i∈I} g_i(count_i)] ≤ ∏_{i∈I} 𝔼[g_i(∑_v Bernoulli(ℙ(agent v picks i)))]`. This is the first step
  of the proof of Lemma `lem:witness`: replacing each updater's categorical choice by independent indicators can
  only raise the expected product.
-/

open MeasureTheory ProbabilityTheory

namespace ReportFacts

/-- `bexp l f = 𝔼[f(∑ Bernoulli(p))]` over the probabilities `p ∈ l`. -/
noncomputable def bexp : List ℝ → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | p :: l, f => p * bexp l (fun k => f (k + 1)) + (1 - p) * bexp l f

/-- All entries of the list lie in `[0, 1]`. -/
def Probs (l : List ℝ) : Prop := ∀ p ∈ l, 0 ≤ p ∧ p ≤ 1

lemma Probs.tail {p : ℝ} {l : List ℝ} (h : Probs (p :: l)) : Probs l :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)

lemma Probs.head {p : ℝ} {l : List ℝ} (h : Probs (p :: l)) : 0 ≤ p ∧ p ≤ 1 :=
  h p List.mem_cons_self

lemma bexp_mono {l : List ℝ} (hl : Probs l) {f g : ℕ → ℝ} (h : ∀ k, f k ≤ g k) :
    bexp l f ≤ bexp l g := by
  induction l generalizing f g with
  | nil => exact h 0
  | cons p l ih =>
    obtain ⟨hp0, hp1⟩ := hl.head
    simp only [bexp]
    have h1 := ih hl.tail (fun k => h (k + 1))
    have h2 := ih hl.tail h
    nlinarith

lemma bexp_const {l : List ℝ} (c : ℝ) : bexp l (fun _ => c) = c := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [bexp, ih]; ring

lemma bexp_nonneg {l : List ℝ} (hl : Probs l) {f : ℕ → ℝ} (h : ∀ k, 0 ≤ f k) : 0 ≤ bexp l f := by
  have := bexp_mono hl (f := fun _ => 0) h
  rwa [bexp_const] at this

lemma bexp_le_one {l : List ℝ} (hl : Probs l) {f : ℕ → ℝ} (h : ∀ k, f k ≤ 1) : bexp l f ≤ 1 := by
  have := bexp_mono hl (g := fun _ => 1) h
  rwa [bexp_const] at this

/-- Shifting a nonincreasing `f` by one lowers `bexp`. -/
lemma bexp_succ_le {l : List ℝ} (hl : Probs l) {f : ℕ → ℝ} (hf : Antitone f) :
    bexp l (fun k => f (k + 1)) ≤ bexp l f :=
  bexp_mono hl fun k => hf (Nat.le_succ k)

/-- For nonincreasing `f`, `a ↦ bexp l (f(a + ·))` is nonincreasing. -/
lemma bexp_shift_antitone {l : List ℝ} (hl : Probs l) {f : ℕ → ℝ} (hf : Antitone f) :
    Antitone fun a => bexp l (fun k => f (a + k)) :=
  fun _ _ hab => bexp_mono hl fun k => hf (by omega)

/-- **Larger probabilities, smaller `bexp`** for nonincreasing `f`. -/
lemma bexp_anti_prob {l l' : List ℝ} (hl : Probs l) (hl' : Probs l')
    (h : List.Forall₂ (· ≤ ·) l l') {f : ℕ → ℝ} (hf : Antitone f) : bexp l' f ≤ bexp l f := by
  induction h generalizing f with
  | nil => exact le_rfl
  | @cons p p' l l' hpp' _ ih =>
    obtain ⟨hp0, hp1⟩ := hl.head
    obtain ⟨hp0', hp1'⟩ := hl'.head
    simp only [bexp]
    have hfs : Antitone fun k => f (k + 1) := fun a b hab => hf (by omega)
    have h1 := ih hl.tail hl'.tail hfs
    have h0 := ih hl.tail hl'.tail hf
    have hB := bexp_succ_le hl.tail hf
    nlinarith

lemma bexp_perm {l l' : List ℝ} (h : l.Perm l') (f : ℕ → ℝ) : bexp l f = bexp l' f := by
  induction h generalizing f with
  | nil => rfl
  | cons p _ ih => simp only [bexp, ih]
  | swap p q l => simp only [bexp]; ring
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- **The union bound, in product form.** For a probability vector `μ` on a finite type and `0 ≤ y_i ≤ x_i`,
`∑_L μ_L ∏_{i∈I} (y_i if L = i else x_i) ≤ ∏_{i∈I} (μ_i y_i + (1-μ_i) x_i)`. -/
theorem union_bound_prod {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (μ : Λ → ℝ) (hμ0 : ∀ i, 0 ≤ μ i)
    (hμ1 : ∑ i, μ i = 1) (x y : Λ → ℝ) (hy : ∀ i, 0 ≤ y i) (hyx : ∀ i, y i ≤ x i) (I : Finset Λ) :
    ∑ L, μ L * ∏ i ∈ I, (if L = i then y i else x i) ≤ ∏ i ∈ I, (μ i * y i + (1 - μ i) * x i) := by
  have hμle : ∀ i, μ i ≤ 1 := fun i => by
    rw [← hμ1]; exact Finset.single_le_sum (fun j _ => hμ0 j) (Finset.mem_univ i)
  have hx : ∀ i, 0 ≤ x i := fun i => (hy i).trans (hyx i)
  -- Strengthen with `Q ≤ P := ∏ x`.
  suffices H : (∑ L, μ L * ∏ i ∈ I, (if L = i then y i else x i) ≤ ∏ i ∈ I, (μ i * y i + (1 - μ i) * x i))
      ∧ ∏ i ∈ I, (μ i * y i + (1 - μ i) * x i) ≤ ∏ i ∈ I, x i from H.1
  induction I using Finset.induction_on with
  | empty => simp [hμ1]
  | @insert a I ha ih =>
    obtain ⟨hRQ, hQP⟩ := ih
    set R := ∑ L, μ L * ∏ i ∈ I, (if L = i then y i else x i)
    set Q := ∏ i ∈ I, (μ i * y i + (1 - μ i) * x i)
    set P := ∏ i ∈ I, x i
    have hQ0 : 0 ≤ Q := Finset.prod_nonneg fun i _ => by nlinarith [hμ0 i, hμle i, hy i, hyx i]
    have hR' : ∑ L, μ L * ∏ i ∈ insert a I, (if L = i then y i else x i)
        = x a * R - (x a - y a) * μ a * P := by
      have hsplit : ∀ L, μ L * ∏ i ∈ insert a I, (if L = i then y i else x i)
          = x a * (μ L * ∏ i ∈ I, (if L = i then y i else x i))
            - (if L = a then (x a - y a) * μ a * P else 0) := by
        intro L
        rw [Finset.prod_insert ha]
        by_cases hL : L = a
        · subst hL
          have : ∏ i ∈ I, (if L = i then y i else x i) = P :=
            Finset.prod_congr rfl fun i hi => by
              rw [if_neg]; rintro rfl; exact ha hi
          rw [if_pos rfl, this, if_pos rfl]; ring
        · rw [if_neg hL, if_neg hL]; ring
      rw [Finset.sum_congr rfl fun L _ => hsplit L, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a)]
    rw [hR', Finset.prod_insert ha, Finset.prod_insert ha]
    constructor
    · have h1 : 0 ≤ x a * (Q - R) := mul_nonneg (hx a) (by linarith)
      have h2 : 0 ≤ μ a * (x a - y a) * (P - Q) :=
        mul_nonneg (mul_nonneg (hμ0 a) (by linarith [hyx a])) (by linarith)
      nlinarith
    · have : μ a * y a + (1 - μ a) * x a ≤ x a := by nlinarith [hμ0 a, hyx a]
      exact mul_le_mul this hQP hQ0 (hx a)

/-- The number of agents with label `i`. -/
def count {m : ℕ} {Y Λ : Type*} [DecidableEq Λ] (lab : Fin m → Y → Λ) (y : Fin m → Y) (i : Λ) : ℕ :=
  (Finset.univ.filter fun v => lab v (y v) = i).card

lemma count_cons {m : ℕ} {Y Λ : Type*} [DecidableEq Λ] (lab : Fin (m + 1) → Y → Λ) (y0 : Y)
    (y : Fin m → Y) (i : Λ) :
    count lab (Fin.cons y0 y) i
      = (if lab 0 y0 = i then 1 else 0) + count (fun v => lab v.succ) y i := by
  simp only [count, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

variable {Y Λ : Type*} [MeasurableSpace Y] [Finite Y] [MeasurableSingletonClass Y]
  [Fintype Λ] [DecidableEq Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]

/-- **Categorical choices against Bernoulli indicators.** `m` agents draw `y_v ~ ρ` independently and take the
labels `lab v (y v)`. For nonincreasing `g_i` with values in `[0,1]` and offsets `a_i`,
`𝔼[∏_{i∈I} g_i(a_i + count_i)] ≤ ∏_{i∈I} bexp [ℙ(lab v = i)]_v (g_i(a_i + ·))`. -/
theorem categorical_le_bernoulli (ρ : Measure Y) [IsProbabilityMeasure ρ] (I : Finset Λ)
    (g : Λ → ℕ → ℝ) (hg : ∀ i, Antitone (g i)) (hg0 : ∀ i k, 0 ≤ g i k) (hg1 : ∀ i k, g i k ≤ 1) :
    ∀ (m : ℕ) (lab : Fin m → Y → Λ) (a : Λ → ℕ),
      ∫ y, ∏ i ∈ I, g i (a i + count lab y i) ∂(Measure.pi fun _ => ρ)
        ≤ ∏ i ∈ I, bexp (List.ofFn fun v => ρ.real (lab v ⁻¹' {i})) (fun k => g i (a i + k)) := by
  have hprobs : ∀ {m} (lab : Fin m → Y → Λ) (i : Λ),
      Probs (List.ofFn fun v => ρ.real (lab v ⁻¹' {i})) := by
    intro m lab i p hp
    obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hp
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  intro m
  induction m with
  | zero =>
    intro lab a
    have hc : ∀ y i, count lab y i = 0 := fun y i => by simp [count]
    simp only [hc, add_zero, List.ofFn_zero, bexp]
    rw [integral_const, probReal_univ, one_smul]
  | succ m ih =>
    intro lab a
    set lab' : Fin m → Y → Λ := fun v => lab v.succ
    -- `B_i(b) = bexp(rest)(g_i(b + ·))`.
    set B : Λ → ℕ → ℝ := fun i b => bexp (List.ofFn fun v => ρ.real (lab' v ⁻¹' {i}))
      (fun k => g i (b + k)) with hB
    have hB0 : ∀ i b, 0 ≤ B i b := fun i b => bexp_nonneg (hprobs lab' i) fun k => hg0 i _
    have hBanti : ∀ i, Antitone (B i) := fun i => bexp_shift_antitone (hprobs lab' i) (hg i)
    -- Split off agent `0`.
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ρ) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Y) 0
    have he : ∀ y0 (y : Fin m → Y), e.symm (y0, y) = Fin.cons y0 y := by
      intro y0 y; ext v
      simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']
    have hsplit : ∫ y, ∏ i ∈ I, g i (a i + count lab y i) ∂(Measure.pi fun _ => ρ)
        = ∫ y0, ∫ y, ∏ i ∈ I, g i ((a i + if lab 0 y0 = i then 1 else 0) + count lab' y i)
            ∂(Measure.pi fun _ : Fin m => ρ) ∂ρ := by
      have h1 : ∫ y, ∏ i ∈ I, g i (a i + count lab y i) ∂(Measure.pi fun _ => ρ)
          = ∫ y, (fun p => ∏ i ∈ I, g i (a i + count lab (e.symm p) i)) (e y)
              ∂(Measure.pi fun _ => ρ) := by
        simp only [MeasurableEquiv.symm_apply_apply]
      have h2 := hmp.integral_comp'
        (fun p : Y × (Fin m → Y) => ∏ i ∈ I, g i (a i + count lab (e.symm p) i))
      have h3 : ∫ p, (fun p : Y × (Fin m → Y) => ∏ i ∈ I, g i (a i + count lab (e.symm p) i)) p
          ∂(ρ.prod (Measure.pi fun _ : Fin m => ρ))
          = ∫ y0, ∫ y, (fun p : Y × (Fin m → Y) => ∏ i ∈ I, g i (a i + count lab (e.symm p) i)) (y0, y)
            ∂(Measure.pi fun _ : Fin m => ρ) ∂ρ :=
        integral_prod _ Integrable.of_finite
      refine h1.trans (h2.trans (h3.trans ?_))
      congr 1; funext y0; congr 1; funext y
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [he, count_cons]; congr 1; ring
    rw [hsplit]
    -- The inner integral, by induction.
    have hinner : ∀ y0, ∫ y, ∏ i ∈ I, g i ((a i + if lab 0 y0 = i then 1 else 0) + count lab' y i)
        ∂(Measure.pi fun _ : Fin m => ρ)
          ≤ ∏ i ∈ I, (if lab 0 y0 = i then B i (a i + 1) else B i (a i)) := by
      intro y0
      refine (ih lab' (fun i => a i + if lab 0 y0 = i then 1 else 0)).trans (le_of_eq ?_)
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> rfl
    refine (integral_mono Integrable.of_finite Integrable.of_finite hinner).trans ?_
    -- The outer integral is a sum over the label of agent `0`.
    set μ0 : Λ → ℝ := fun L => ρ.real (lab 0 ⁻¹' {L})
    have hlab : Measurable (lab 0) := Measurable.of_discrete
    have houter : ∫ y0, ∏ i ∈ I, (if lab 0 y0 = i then B i (a i + 1) else B i (a i)) ∂ρ
        = ∑ L, μ0 L * ∏ i ∈ I, (if L = i then B i (a i + 1) else B i (a i)) := by
      set F : Λ → ℝ := fun L => ∏ i ∈ I, (if L = i then B i (a i + 1) else B i (a i))
      have hF : ∫ y0, F (lab 0 y0) ∂ρ = ∫ L, F L ∂(ρ.map (lab 0)) :=
        (integral_map hlab.aemeasurable Integrable.of_finite.aestronglyMeasurable).symm
      show ∫ y0, F (lab 0 y0) ∂ρ = _
      rw [hF, integral_fintype (hf := Integrable.of_finite)]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [map_measureReal_apply hlab (measurableSet_singleton L), smul_eq_mul]
    have hμ1 : ∑ L, μ0 L = 1 := by
      have h := sum_measureReal_singleton (μ := ρ.map (lab 0)) (Finset.univ : Finset Λ)
      simp only [Finset.coe_univ, probReal_univ] at h
      rw [← h]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [map_measureReal_apply hlab (measurableSet_singleton L)]
    rw [houter]
    refine (union_bound_prod μ0 (fun L => measureReal_nonneg) hμ1 (fun i => B i (a i))
      (fun i => B i (a i + 1)) (fun i => hB0 i _) (fun i => hBanti i (Nat.le_succ _)) I).trans
      (le_of_eq ?_)
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [List.ofFn_succ, bexp]
    simp only [hB, μ0, lab']
    congr 2
    congr 1; funext k; congr 1; ring

end ReportFacts

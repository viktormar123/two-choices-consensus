import ReportFacts.SupportStep
import ReportFacts.LargeFinish
import ReportFacts.Witness
import ReportFacts.EnergyDrift
import ReportFacts.SupportFacts
import ReportFacts.ChangeOfMeasure

/-!
# Lemma `lem:supportincrement` (Growth of the largest group)

The report's proof, with its constants `m̲ = m - b`, `d = m - 8b`, `J = m + b`, `h = ⌈n/m⌉`, `α = 10⁻⁴`:

* **Drift phase** (`drift_phase`): while `D_t ≤ m - 8b`, the largest group drifts up. `support_hit` with
  `λ = b/(2m)`; the exponent `K ≤ 0` comes from `1 - p + pe^{-λ} ≤ exp(-p(1-e^{-λ}))`,
  `1 + q(e^λ-1) ≤ exp(q(e^λ-1))`, `|e^x - 1 - x| ≤ x²` and `drift_low` (`KP_bound`). Failure `≤ 2e^{-b²/(2m)}`.
* **High-`D` phase** (`high_phase`): at the first round with `D_t > m - 8b` (strong Markov, `restart_le`),
  the groups of size `≥ m - 16b` hold `≥ 8n/17` agents (`many_near_top`). Lemma `lem:witness` with the schedule
  `d_t = J` gives each a separate chance, and `scalar_hit_lower` bounds each chance below by `n^{-1/4}`.
* **The scalar chance** (`scalar_hit_lower`): the change of measure is done one round at a time on the scalar
  chain itself. The tilted chain `Q` raises the birth probability of states `j ≥ m - 17b` to `((m+20b)/n)²`.
  Under `Q` the chain reaches `J` with probability `≥ 1/2` (`qavoid_mgf`, an exponential supermartingale in
  recursion form, with `drift_tilted`, `KQ_bound`). Cauchy–Schwarz per Bernoulli trial (`cs_pair_tilt`,
  `bexp_cs`) gives `Q(hit)² ≤ ρ^{nh}·P(hit)` (`qavoid_cs`), with `ρ = 1 + 16000b²/n²` (`tilt_ratio`).
  This replaces the report's coupling with the walk `Δ` and its Bernstein bound under `Q`.
* **Assembly**: `supportincrement_explicit` (from a start with largest group `m`, `log n ≤ m`, `2m⁴ ≤ n`,
  `log n ≥ 10⁹`), `supportincrement` (the exact hypothesis `hsupp` of `largefinish_first`),
  `supportincrement_asymptotic` (threshold depending only on `C₂`, for `A ≤ C₂ log²n + 1`), and
  `largefinish_first_proved` (`largefinish_first` with `hsupp` discharged; Theorem `thm:completion` stays a
  hypothesis).
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts

/-- `bexp` is affine in the function. -/
lemma bexp_affine (l : List ℝ) (a c : ℝ) (f : ℕ → ℝ) :
    bexp l (fun k => a + c * f k) = a + c * bexp l f := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih =>
    simp only [bexp]
    rw [ih (fun k => f (k + 1)), ih f]
    ring

lemma bexp_smul (l : List ℝ) (c : ℝ) (f : ℕ → ℝ) :
    bexp l (fun k => c * f k) = c * bexp l f := by
  have := bexp_affine l 0 c f
  simpa using this

lemma bexp_one_sub (l : List ℝ) (f : ℕ → ℝ) :
    bexp l (fun k => 1 - f k) = 1 - bexp l f := by
  have := bexp_affine l 1 (-1) f
  simp only [neg_one_mul, ← sub_eq_add_neg] at this
  exact this

/-- The moment generating function of a sum of independent Bernoulli variables. -/
lemma bexp_exp (l : List ℝ) (lam a : ℝ) :
    bexp l (fun k => exp (-lam * ((k : ℝ) + a)))
      = exp (-lam * a) * (l.map fun p => 1 - p + p * exp (-lam)).prod := by
  induction l generalizing a with
  | nil => simp [bexp]
  | cons p l ih =>
    simp only [bexp, List.map_cons, List.prod_cons]
    have h1 : (fun k : ℕ => exp (-lam * (((k + 1 : ℕ) : ℝ) + a)))
        = fun k : ℕ => exp (-lam * ((k : ℝ) + (a + 1))) := by
      funext k; push_cast; ring_nf
    rw [h1, ih (a + 1), ih a]
    have : exp (-lam * (a + 1)) = exp (-lam * a) * exp (-lam) := by rw [← exp_add]; ring_nf
    rw [this]; ring

/-- **One Bernoulli trial, Cauchy–Schwarz, unchanged probability.** -/
lemma cs_pair_same {s ρ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ : 1 ≤ ρ) (a b : ℝ) :
    (s * a + (1 - s) * b) ^ 2 ≤ ρ * (s * a ^ 2 + (1 - s) * b ^ 2) := by
  have h1 : (s * a + (1 - s) * b) ^ 2 ≤ s * a ^ 2 + (1 - s) * b ^ 2 := by
    have : s * a ^ 2 + (1 - s) * b ^ 2 - (s * a + (1 - s) * b) ^ 2 = s * (1 - s) * (a - b) ^ 2 := by ring
    have : 0 ≤ s * (1 - s) * (a - b) ^ 2 := mul_nonneg (mul_nonneg hs0 (by linarith)) (sq_nonneg _)
    linarith
  have h2 : 0 ≤ s * a ^ 2 + (1 - s) * b ^ 2 :=
    add_nonneg (mul_nonneg hs0 (sq_nonneg _)) (mul_nonneg (by linarith) (sq_nonneg _))
  nlinarith

/-- **One Bernoulli trial, Cauchy–Schwarz, changed probability.** If the success probability `p ∈ (0,1)`
under `P` is changed to `ψ` under `Q`, then `(𝔼_Q g)² ≤ (1 + (ψ-p)²/(p(1-p)))·𝔼_P g²`. -/
lemma cs_pair_tilt {p ψ ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ : 1 + (ψ - p) ^ 2 / (p * (1 - p)) ≤ ρ) (a b : ℝ) :
    (ψ * a + (1 - ψ) * b) ^ 2 ≤ ρ * (p * a ^ 2 + (1 - p) * b ^ 2) := by
  have hq : 0 < 1 - p := by linarith
  have hpq : 0 < p * (1 - p) := mul_pos hp0 hq
  have e : (1 + (ψ - p) ^ 2 / (p * (1 - p))) * (p * a ^ 2 + (1 - p) * b ^ 2) - (ψ * a + (1 - ψ) * b) ^ 2
      = (ψ * (1 - p) * b - (1 - ψ) * p * a) ^ 2 / (p * (1 - p)) := by
    field_simp; ring
  have h0 : 0 ≤ (ψ * (1 - p) * b - (1 - ψ) * p * a) ^ 2 / (p * (1 - p)) := by positivity
  have h2 : 0 ≤ p * a ^ 2 + (1 - p) * b ^ 2 :=
    add_nonneg (mul_nonneg hp0.le (sq_nonneg _)) (mul_nonneg hq.le (sq_nonneg _))
  have := mul_le_mul_of_nonneg_right hρ h2
  linarith

/-- **Cauchy–Schwarz for `bexp` (the change of measure).** For pairs `(p_v, ψ_v)` of success probabilities
under `P` and `Q`, each satisfying the one-trial bound with constant `ρ`,
`(𝔼_Q g)² ≤ ρ^N · 𝔼_P g²`, where `N` is the number of trials. -/
lemma bexp_cs {ρ : ℝ} (hρ : 0 ≤ ρ) (L : List (ℝ × ℝ)) (g : ℕ → ℝ)
    (hL : ∀ x ∈ L, 0 ≤ x.1 ∧ x.1 ≤ 1 ∧
      ∀ a b : ℝ, (x.2 * a + (1 - x.2) * b) ^ 2 ≤ ρ * (x.1 * a ^ 2 + (1 - x.1) * b ^ 2)) :
    (bexp (L.map Prod.snd) g) ^ 2 ≤ ρ ^ L.length * bexp (L.map Prod.fst) (fun k => g k ^ 2) := by
  induction L generalizing g with
  | nil => simp [bexp]
  | cons x L ih =>
    have hL' : ∀ y ∈ L, 0 ≤ y.1 ∧ y.1 ≤ 1 ∧
        ∀ a b : ℝ, (y.2 * a + (1 - y.2) * b) ^ 2 ≤ ρ * (y.1 * a ^ 2 + (1 - y.1) * b ^ 2) :=
      fun y hy => hL y (List.mem_cons_of_mem _ hy)
    obtain ⟨hx0, hx1, hx⟩ := hL x List.mem_cons_self
    simp only [List.map_cons, bexp, List.length_cons]
    set X1 := bexp (L.map Prod.snd) (fun k => g (k + 1))
    set Y1 := bexp (L.map Prod.snd) g
    set X0 := bexp (L.map Prod.fst) (fun k => g (k + 1) ^ 2)
    set Y0 := bexp (L.map Prod.fst) (fun k => g k ^ 2)
    have hX := ih (fun k => g (k + 1)) hL'
    have hY := ih g hL'
    have h1 := hx X1 Y1
    have h2 : x.1 * X1 ^ 2 + (1 - x.1) * Y1 ^ 2
        ≤ x.1 * (ρ ^ L.length * X0) + (1 - x.1) * (ρ ^ L.length * Y0) :=
      add_le_add (mul_le_mul_of_nonneg_left hX hx0) (mul_le_mul_of_nonneg_left hY (by linarith))
    calc (x.2 * X1 + (1 - x.2) * Y1) ^ 2 ≤ ρ * (x.1 * X1 ^ 2 + (1 - x.1) * Y1 ^ 2) := h1
      _ ≤ ρ * (x.1 * (ρ ^ L.length * X0) + (1 - x.1) * (ρ ^ L.length * Y0)) :=
          mul_le_mul_of_nonneg_left h2 hρ
      _ = ρ ^ (L.length + 1) * (x.1 * X0 + (1 - x.1) * Y0) := by ring

/-- `(1 + x)^N ≤ e^{N x}` for `1 + x ≥ 0`. -/
lemma one_add_pow_le_exp {x : ℝ} (hx : 0 ≤ 1 + x) (N : ℕ) : (1 + x) ^ N ≤ exp (N * x) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ hx (by linarith [add_one_le_exp x]) N

/-- **The exponent `K`.** For `0 ≤ λ ≤ 1` and `A, B ≥ 0`,
`-A(1 - e^{-λ}) + B(e^{λ} - 1) ≤ -λ(A - B) + λ²(A + B)`, from `|e^x - 1 - x| ≤ x²` for `|x| ≤ 1`. -/
lemma K_le {lam A B : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    -A * (1 - exp (-lam)) + B * (exp lam - 1) ≤ -lam * (A - B) + lam ^ 2 * (A + B) := by
  have h1 := abs_exp_sub_one_sub_id_le (x := lam) (by rw [abs_of_nonneg hl0]; exact hl1)
  have h2 := abs_exp_sub_one_sub_id_le (x := -lam) (by rw [abs_neg, abs_of_nonneg hl0]; exact hl1)
  have h1' : exp lam - 1 ≤ lam + lam ^ 2 := by linarith [(abs_le.1 h1).2]
  have h2' : lam - lam ^ 2 ≤ 1 - exp (-lam) := by
    have := (abs_le.1 h2).2; rw [neg_sq] at this; linarith
  have := mul_le_mul_of_nonneg_left h1' hB
  have := mul_le_mul_of_nonneg_left h2' hA
  nlinarith

end ReportFacts

namespace ReportFacts.TwoChoices

/-! Part B: the scalar chain of Lemma `lem:witness` with the constant schedule `d_t = J`, and a tilted copy. -/

variable {n : ℕ} [NeZero n]

/-- The success probabilities of the scalar kernel `𝒦` with schedule value `J` at state `j`
(the list in `kernelExp n J`). -/
noncomputable def sList (n J j : ℕ) : List ℝ :=
  List.replicate (n - j) (((j : ℝ) / n) ^ 2) ++ List.replicate j (1 - (J : ℝ) / n + ((j : ℝ) / n) ^ 2)

/-- The tilted birth probability: `ψ₁` from state `mq` on, unchanged below. -/
noncomputable def psiQ (n mq : ℕ) (ψ1 : ℝ) (j : ℕ) : ℝ := if mq ≤ j then ψ1 else ((j : ℝ) / n) ^ 2

/-- The tilted kernel `Q`: births with probability `psiQ`, holders as in `𝒦`. -/
noncomputable def qList (n J mq : ℕ) (ψ1 : ℝ) (j : ℕ) : List ℝ :=
  List.replicate (n - j) (psiQ n mq ψ1 j) ++ List.replicate j (1 - (J : ℝ) / n + ((j : ℝ) / n) ^ 2)

/-- The pairs `(P-probability, Q-probability)` of the trials at state `j`. -/
noncomputable def pairList (n J mq : ℕ) (ψ1 : ℝ) (j : ℕ) : List (ℝ × ℝ) :=
  List.replicate (n - j) ((((j : ℝ) / n) ^ 2), psiQ n mq ψ1 j)
    ++ List.replicate j ((1 - (J : ℝ) / n + ((j : ℝ) / n) ^ 2), (1 - (J : ℝ) / n + ((j : ℝ) / n) ^ 2))

lemma pairList_fst (n J mq : ℕ) (ψ1 : ℝ) (j : ℕ) : (pairList n J mq ψ1 j).map Prod.fst = sList n J j := by
  simp [pairList, sList, List.map_replicate]

lemma pairList_snd (n J mq : ℕ) (ψ1 : ℝ) (j : ℕ) : (pairList n J mq ψ1 j).map Prod.snd = qList n J mq ψ1 j := by
  simp [pairList, qList, List.map_replicate]

lemma pairList_length (n J mq : ℕ) (ψ1 : ℝ) {j : ℕ} (hj : j ≤ n) : (pairList n J mq ψ1 j).length = n := by
  simp [pairList]; omega

/-- Avoidance probabilities of `J` for the tilted chain, by backward recursion. -/
noncomputable def qavoid (n J mq : ℕ) (ψ1 : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun j => if j < J then 1 else 0
  | k + 1 => fun j => if j < J then bexp (qList n J mq ψ1 j) (qavoid n J mq ψ1 k) else 0

omit [NeZero n] in
lemma avoid_const_succ (J H k j : ℕ) :
    avoid (n := n) J H (fun _ => (J : ℝ)) (k + 1) j
      = if j < J then bexp (sList n J j) (avoid (n := n) J H (fun _ => (J : ℝ)) k) else 0 := rfl

lemma qList_probs {J mq : ℕ} {ψ1 : ℝ} (hA : Admissible n J J) (hψ0 : 0 ≤ ψ1) (hψ1 : ψ1 ≤ 1)
    {j : ℕ} (hj : j < J) : Probs (qList n J mq ψ1 j) := by
  have hp := hA.p_mem hj
  have hq := hA.q_mem hj
  refine probs_append (probs_replicate ?_ ?_ _) (probs_replicate hq.1 hq.2 _)
  · unfold psiQ; split_ifs <;> linarith [hp.1]
  · unfold psiQ; split_ifs <;> linarith [hp.2]

lemma qavoid_mem {J mq : ℕ} {ψ1 : ℝ} (hA : Admissible n J J) (hψ0 : 0 ≤ ψ1) (hψ1 : ψ1 ≤ 1) (k j : ℕ) :
    0 ≤ qavoid n J mq ψ1 k j ∧ qavoid n J mq ψ1 k j ≤ 1 := by
  induction k generalizing j with
  | zero => simp only [qavoid]; split_ifs <;> norm_num
  | succ k ih =>
    simp only [qavoid]
    split_ifs with hj
    · exact ⟨bexp_nonneg (qList_probs hA hψ0 hψ1 hj) fun i => (ih i).1,
        bexp_le_one (qList_probs hA hψ0 hψ1 hj) fun i => (ih i).2⟩
    · norm_num

/-- **The tilted chain climbs (exponential supermartingale in recursion form).** If from every state
`mq ≤ j < J` one tilted step satisfies `𝔼_Q e^{-λ X'} ≤ e^{-λ j}·e^K` with `K ≤ 0`, then the probability that the
tilted chain from `j` avoids `J` for `k` steps is at most `e^{-λ(j - mq + 1)} + e^{λ(J - 1 - j) + kK}`. -/
lemma qavoid_mgf {J mq : ℕ} {ψ1 lam K : ℝ} (hA : Admissible n J J) (hψ0 : 0 ≤ ψ1) (hψ1 : ψ1 ≤ 1)
    (hl : 0 ≤ lam) (hK0 : K ≤ 0)
    (hstep : ∀ j, mq ≤ j → j < J →
      bexp (qList n J mq ψ1 j) (fun x => exp (-lam * ((x : ℝ) + 0))) ≤ exp (-lam * j) * exp K)
    (k j : ℕ) :
    qavoid n J mq ψ1 k j ≤ exp (-(lam * ((j : ℝ) - mq + 1))) + exp (lam * ((J : ℝ) - 1 - j) + k * K) := by
  induction k generalizing j with
  | zero =>
    simp only [qavoid]
    split_ifs with hj
    · have : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
      have h1 : 1 ≤ exp (lam * ((J : ℝ) - 1 - j) + ((0 : ℕ) : ℝ) * K) := by
        rw [one_le_exp_iff]; push_cast; nlinarith
      linarith [exp_pos (-(lam * ((j : ℝ) - mq + 1)))]
    · positivity
  | succ k ih =>
    simp only [qavoid]
    split_ifs with hj
    · by_cases hmq : mq ≤ j
      · set C := exp (lam * ((mq : ℝ) - 1)) + exp (lam * ((J : ℝ) - 1) + k * K)
        have hpt : ∀ x : ℕ, qavoid n J mq ψ1 k x ≤ C * exp (-lam * ((x : ℝ) + 0)) := fun x => by
          refine (ih x).trans (le_of_eq ?_)
          simp only [C, add_mul, ← exp_add]
          congr 1 <;> congr 1 <;> ring
        have h1 := bexp_mono (qList_probs (mq := mq) hA hψ0 hψ1 hj) hpt
        rw [bexp_smul] at h1
        have hC : 0 ≤ C := by positivity
        have h2 := mul_le_mul_of_nonneg_left (hstep j hmq hj) hC
        have e : C * (exp (-lam * j) * exp K)
            = exp (lam * ((mq : ℝ) - 1) + (-lam * j + K))
              + exp (lam * ((J : ℝ) - 1 - j) + ((k + 1 : ℕ) : ℝ) * K) := by
          simp only [C, add_mul, ← exp_add]
          congr 1; congr 1; push_cast; ring
        have h3 : exp (lam * ((mq : ℝ) - 1) + (-lam * j + K)) ≤ exp (-(lam * ((j : ℝ) - mq + 1))) :=
          exp_le_exp.2 (by nlinarith)
        linarith
      · have hlt : (j : ℝ) + 1 ≤ mq := by exact_mod_cast (not_le.1 hmq)
        have h1 : 1 ≤ exp (-(lam * ((j : ℝ) - mq + 1))) := by
          rw [one_le_exp_iff]; nlinarith
        linarith [(qavoid_mem (mq := mq) hA hψ0 hψ1 (k + 1) j).2, exp_pos (lam * ((J : ℝ) - 1 - j) + ((k + 1 : ℕ) : ℝ) * K),
          show qavoid n J mq ψ1 (k + 1) j = bexp (qList n J mq ψ1 j) (qavoid n J mq ψ1 k) by
            simp [qavoid, hj]]
    · positivity

/-- **The change of measure along the scalar chain.** If every trial pair satisfies the one-trial
Cauchy–Schwarz bound with constant `ρ ≥ 1`, then
`(ℙ_Q(hit J within k steps))² ≤ ρ^{n k}·ℙ_P(hit J within k steps)` from every state. This is the report's
`P(𝒜) ≥ Q(𝒜)²/𝔼_P[(dQ/dP)²]`, applied one round at a time. -/
lemma qavoid_cs {J mq H : ℕ} {ψ1 ρ : ℝ} (hA : Admissible n J J) (hρ : 1 ≤ ρ)
    (htilt : ∀ j, mq ≤ j → j < J → 0 < ((j : ℝ) / n) ^ 2 ∧ ((j : ℝ) / n) ^ 2 < 1 ∧
      1 + (ψ1 - ((j : ℝ) / n) ^ 2) ^ 2 / (((j : ℝ) / n) ^ 2 * (1 - ((j : ℝ) / n) ^ 2)) ≤ ρ)
    (k j : ℕ) :
    (1 - qavoid n J mq ψ1 k j) ^ 2 ≤ ρ ^ (n * k) * (1 - avoid (n := n) J H (fun _ => (J : ℝ)) k j) := by
  induction k generalizing j with
  | zero =>
    simp only [qavoid, avoid, mul_zero, pow_zero, one_mul]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [avoid_const_succ]
    simp only [qavoid]
    split_ifs with hj
    · have hjn : j ≤ n := hj.le.trans hA.J_le
      have hpr : Probs (sList n J j) := kernel_probs hA hj
      have hp := hA.p_mem hj
      have hq := hA.q_mem hj
      have hL : ∀ x ∈ pairList n J mq ψ1 j, 0 ≤ x.1 ∧ x.1 ≤ 1 ∧
          ∀ a b : ℝ, (x.2 * a + (1 - x.2) * b) ^ 2 ≤ ρ * (x.1 * a ^ 2 + (1 - x.1) * b ^ 2) := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · rw [List.eq_of_mem_replicate hx]
          refine ⟨hp.1, hp.2, fun a b => ?_⟩
          simp only [psiQ]
          split_ifs with hmq
          · obtain ⟨h0, h1, h2⟩ := htilt j hmq hj
            exact cs_pair_tilt h0 h1 h2 a b
          · exact cs_pair_same hp.1 hp.2 hρ a b
        · rw [List.eq_of_mem_replicate hx]
          exact ⟨hq.1, hq.2, fun a b => cs_pair_same hq.1 hq.2 hρ a b⟩
      have hcs := bexp_cs (by linarith) (pairList n J mq ψ1 j) (fun x => 1 - qavoid n J mq ψ1 k x) hL
      rw [pairList_fst, pairList_snd, pairList_length _ _ _ _ hjn, bexp_one_sub] at hcs
      have hmono := bexp_mono hpr (f := fun x => (1 - qavoid n J mq ψ1 k x) ^ 2)
        (g := fun x => ρ ^ (n * k) * (1 - avoid (n := n) J H (fun _ => (J : ℝ)) k x)) (fun x => ih x)
      rw [bexp_smul, bexp_one_sub] at hmono
      have hρn : 0 ≤ ρ ^ n := pow_nonneg (by linarith) n
      calc (1 - bexp (qList n J mq ψ1 j) (qavoid n J mq ψ1 k)) ^ 2
          ≤ ρ ^ n * bexp (sList n J j) (fun x => (1 - qavoid n J mq ψ1 k x) ^ 2) := hcs
        _ ≤ ρ ^ n * (ρ ^ (n * k) * (1 - bexp (sList n J j) (avoid (n := n) J H (fun _ => (J : ℝ)) k))) :=
            mul_le_mul_of_nonneg_left hmono hρn
        _ = ρ ^ (n * (k + 1)) * (1 - bexp (sList n J j) (avoid (n := n) J H (fun _ => (J : ℝ)) k)) := by
            rw [← mul_assoc, ← pow_add]; ring_nf
    · simp only [sub_zero, one_pow, mul_one]
      exact one_le_pow₀ hρ

omit [NeZero n] in
/-- One tilted step in closed form: for `mq ≤ j < J`,
`𝔼_Q e^{-λX'} = (1-ψ₁+ψ₁e^{-λ})^{n-j}(1-s+se^{-λ})^j` with `s = 1 - J/n + (j/n)²`. -/
lemma qList_mgf {J mq : ℕ} {ψ1 : ℝ} (lam : ℝ) {j : ℕ} (hmq : mq ≤ j) :
    bexp (qList n J mq ψ1 j) (fun x => exp (-lam * ((x : ℝ) + 0)))
      = (1 - ψ1 + ψ1 * exp (-lam)) ^ (n - j)
        * (1 - (1 - (J : ℝ) / n + ((j : ℝ) / n) ^ 2) + (1 - (J : ℝ) / n + ((j : ℝ) / n) ^ 2) * exp (-lam)) ^ j := by
  rw [bexp_exp, qList, psiQ]
  simp [hmq, List.map_replicate, List.prod_replicate]

end ReportFacts.TwoChoices

namespace ReportFacts

/-! Part C: the numbers. -/

/-- **The tilted step bound.** For `ψ, s ∈ [0,1]`, `1 - s ≤ q`, `λ ≥ 0` and `j ≤ J ≤ n`:
`(1-ψ+ψe^{-λ})^{n-j}(1-s+se^{-λ})^j ≤ e^{-λj}·exp(-(n-J)ψ(1-e^{-λ}) + Jq(e^λ-1))`. -/
lemma tilted_step_le {n j J : ℕ} {ψ s q lam : ℝ} (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (hs1 : s ≤ 1)
    (hsq : 1 - s ≤ q) (hl : 0 ≤ lam) (hjJ : j ≤ J) (hJn : J ≤ n) :
    (1 - ψ + ψ * exp (-lam)) ^ (n - j) * (1 - s + s * exp (-lam)) ^ j
      ≤ exp (-lam * j) * exp (-((n - J : ℕ) : ℝ) * ψ * (1 - exp (-lam)) + J * q * (exp lam - 1)) := by
  have he1 : exp (-lam) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have he0 : 0 < exp (-lam) := exp_pos _
  have hE1 : 1 ≤ exp lam := one_le_exp hl
  have ha0 : 0 ≤ 1 - ψ + ψ * exp (-lam) := by nlinarith
  have ha1 : 1 - ψ + ψ * exp (-lam) ≤ 1 := by nlinarith
  have h1 : (1 - ψ + ψ * exp (-lam)) ^ (n - j) ≤ exp (((n - J : ℕ) : ℝ) * (-ψ * (1 - exp (-lam)))) := by
    refine (pow_le_pow_of_le_one ha0 ha1 (by omega : n - J ≤ n - j)).trans ?_
    have := one_add_pow_le_exp (x := -ψ * (1 - exp (-lam))) (by nlinarith) (n - J)
    convert this using 2; ring
  have hq0 : 0 ≤ q := by linarith
  have e2 : 1 - s + s * exp (-lam) = exp (-lam) * (1 + (1 - s) * (exp lam - 1)) := by
    have : exp (-lam) * exp lam = 1 := by rw [← exp_add]; simp
    linear_combination (s - 1) * this
  have h2 : (1 + (1 - s) * (exp lam - 1)) ^ j ≤ exp (J * (q * (exp lam - 1))) := by
    have hb0 : 1 ≤ 1 + (1 - s) * (exp lam - 1) := by nlinarith
    have hb1 : 1 + (1 - s) * (exp lam - 1) ≤ 1 + q * (exp lam - 1) := by nlinarith
    calc (1 + (1 - s) * (exp lam - 1)) ^ j ≤ (1 + q * (exp lam - 1)) ^ j :=
          pow_le_pow_left₀ (by linarith) hb1 j
      _ ≤ (1 + q * (exp lam - 1)) ^ J := pow_le_pow_right₀ (by nlinarith) hjJ
      _ ≤ exp (J * (q * (exp lam - 1))) := one_add_pow_le_exp (by nlinarith) J
  have hexpj : exp (-lam) ^ j = exp (-lam * j) := by rw [← exp_nat_mul]; ring_nf
  rw [e2, mul_pow, hexpj]
  have hpos : 0 ≤ (1 + (1 - s) * (exp lam - 1)) ^ j := pow_nonneg (by nlinarith) j
  calc (1 - ψ + ψ * exp (-lam)) ^ (n - j) * (exp (-lam * j) * (1 + (1 - s) * (exp lam - 1)) ^ j)
      ≤ exp (((n - J : ℕ) : ℝ) * (-ψ * (1 - exp (-lam)))) * (exp (-lam * j) * exp (J * (q * (exp lam - 1)))) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (exp_pos _).le) (by positivity) (exp_pos _).le
    _ = _ := by rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring

/-- **The drift-phase step bound** (the hypothesis of `support_hit`):
`(1-p+pe^{-λ})^{n-J}(1-q+qe^{λ})^J ≤ exp(-(n-J)p(1-e^{-λ}) + Jq(e^λ-1))` for `p ∈ [0,1]`, `q ≥ 0`, `λ ≥ 0`. -/
lemma drift_step_le {N J : ℕ} {p q lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hl : 0 ≤ lam) :
    (1 - p + p * exp (-lam)) ^ N * (1 - q + q * exp lam) ^ J
      ≤ exp (-(N : ℝ) * p * (1 - exp (-lam)) + J * q * (exp lam - 1)) := by
  have he1 : exp (-lam) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have he0 : 0 < exp (-lam) := exp_pos _
  have hE1 : 1 ≤ exp lam := one_le_exp hl
  have h1 := one_add_pow_le_exp (x := -p * (1 - exp (-lam))) (by nlinarith) N
  have h2 := one_add_pow_le_exp (x := q * (exp lam - 1)) (by nlinarith) J
  have e1 : 1 + -p * (1 - exp (-lam)) = 1 - p + p * exp (-lam) := by ring
  have e2 : 1 + q * (exp lam - 1) = 1 - q + q * exp lam := by ring
  rw [e1] at h1; rw [e2] at h2
  calc (1 - p + p * exp (-lam)) ^ N * (1 - q + q * exp lam) ^ J
      ≤ exp (N * (-p * (1 - exp (-lam)))) * exp (J * (q * (exp lam - 1))) :=
        mul_le_mul h1 h2 (pow_nonneg (by nlinarith) _) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- **The tilted trials** in the proof of Lemma `lem:supportincrement`: for `m - 17b ≤ j ≤ m + b`, `200b ≤ m`
and `8m² ≤ n²`, the birth probability `p₀ = (j/n)²` lies in `(0,1)`, and raising it to `ψ₁ = ((m+20b)/n)²`
costs the factor `1 + (ψ₁-p₀)²/(p₀(1-p₀)) ≤ 1 + 16000·b²/n²`. -/
lemma tilt_ratio {m b n j : ℝ} (hb : 0 < b) (hbm : 200 * b ≤ m) (hj1 : m - 17 * b ≤ j) (hj2 : j ≤ m + b)
    (hn0 : 0 < n) (hn : 8 * m ^ 2 ≤ n ^ 2) :
    0 < (j / n) ^ 2 ∧ (j / n) ^ 2 < 1 ∧
      1 + (((m + 20 * b) / n) ^ 2 - (j / n) ^ 2) ^ 2 / ((j / n) ^ 2 * (1 - (j / n) ^ 2))
        ≤ 1 + 16000 * b ^ 2 / n ^ 2 := by
  set u := j / n with hu
  set w := (m + 20 * b) / n with hw
  set M := m / n with hM
  set B := b / n with hB
  have hB0 : 0 < B := div_pos hb hn0
  have hBM : 200 * B ≤ M := by rw [hB, hM, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hbm hn0.le
  have hu1 : M - 17 * B ≤ u := by
    rw [hu, hM, hB, mul_div_assoc', div_sub_div_same]; exact div_le_div_of_nonneg_right hj1 hn0.le
  have hu2 : u ≤ M + B := by
    rw [hu, hM, hB, ← add_div]; exact div_le_div_of_nonneg_right hj2 hn0.le
  have hwu : w = M + 20 * B := by rw [hw, hM, hB]; ring
  have hM8 : 8 * M ^ 2 ≤ 1 := by
    rw [hM, div_pow, mul_div_assoc', div_le_one (by positivity)]; exact hn
  have hupos : 0.9 * M ≤ u := by linarith
  have hM0 : 0 < M := by linarith
  have hu0 : 0 < u := by linarith
  have hu2lo : 0.81 * M ^ 2 ≤ u ^ 2 := by nlinarith
  have hu2hi : u ^ 2 ≤ 1 / 2 := by nlinarith
  have hdlo : 0 ≤ w ^ 2 - u ^ 2 := by nlinarith
  have hdhi : w ^ 2 - u ^ 2 ≤ 80 * M * B := by
    have e : w ^ 2 - u ^ 2 = (w - u) * (w + u) := by ring
    rw [e]
    have h1 : w - u ≤ 37 * B := by linarith
    have h2 : w + u ≤ 2 * M + 21 * B := by linarith
    have h3 : 0 ≤ w - u := by linarith
    calc (w - u) * (w + u) ≤ 37 * B * (2 * M + 21 * B) := mul_le_mul h1 h2 (by linarith) (by linarith)
      _ ≤ 80 * M * B := by nlinarith
  have hsq : (w ^ 2 - u ^ 2) ^ 2 ≤ 6400 * M ^ 2 * B ^ 2 := by
    have := pow_le_pow_left₀ hdlo hdhi 2
    nlinarith
  have hvar : 0.405 * M ^ 2 ≤ u ^ 2 * (1 - u ^ 2) := by nlinarith
  have hpos : 0 < u ^ 2 * (1 - u ^ 2) := by nlinarith
  refine ⟨by positivity, by linarith, ?_⟩
  have hB2 : 16000 * b ^ 2 / n ^ 2 = 16000 * B ^ 2 := by rw [hB, div_pow, mul_div_assoc]
  rw [hB2]
  have : (w ^ 2 - u ^ 2) ^ 2 / (u ^ 2 * (1 - u ^ 2)) ≤ 16000 * B ^ 2 := by
    rw [div_le_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left hvar (by positivity : (0 : ℝ) ≤ 16000 * B ^ 2)
    nlinarith
  linarith

/-- **The exponent under `Q`.** With `J = m + b`, `ψ₁ = ((m+20b)/n)²`, `λ = b/m`, `1 ≤ b`, `200b ≤ m` and
`m² ≤ n`: `-(n-J)ψ₁(1-e^{-λ}) + J(J/n)(e^λ-1) ≤ -27b²/n`. This uses `drift_tilted`. -/
lemma KQ_bound {m b n : ℝ} (hb : 1 ≤ b) (hbm : 200 * b ≤ m) (hmn : m ^ 2 ≤ n) :
    -(n - (m + b)) * ((m + 20 * b) / n) ^ 2 * (1 - exp (-(b / m)))
      + (m + b) * ((m + b) / n) * (exp (b / m) - 1) ≤ -27 * b ^ 2 / n := by
  have hm : 0 < m := by linarith
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hmn
  have hJn : m + b ≤ n := by nlinarith
  set A := (n - (m + b)) * ((m + 20 * b) / n) ^ 2
  set B := (m + b) * ((m + b) / n)
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) (sq_nonneg _)
  have hB0 : 0 ≤ B := mul_nonneg (by linarith) (div_nonneg (by linarith) hn.le)
  have hl0 : 0 ≤ b / m := div_nonneg (by linarith) hm.le
  have hl1 : b / m ≤ 1 := (div_le_one hm).2 (by linarith)
  have hK := K_le hl0 hl1 hA0 hB0
  have hsmall : (m + b) * (m + 20 * b) ^ 2 / n ≤ 8 * m * b := by
    rw [div_le_iff₀ hn]
    have h1 : (m + 20 * b) ^ 2 ≤ 1.21 * m ^ 2 := by nlinarith
    have h2 : (m + b) * (m + 20 * b) ^ 2 ≤ 1.005 * m * (1.21 * m ^ 2) :=
      mul_le_mul (by linarith) h1 (sq_nonneg _) (by positivity)
    have h3 : m * m ^ 2 ≤ m * n := mul_le_mul_of_nonneg_left hmn hm.le
    have h4 : m * n ≤ b * (m * n) := le_mul_of_one_le_left (by positivity) hb
    nlinarith
  have hdrift := drift_tilted hn hsmall
  have hAB : 30 * m * b / n ≤ A - B := by
    have e : A - B = ((1 - (m + b) / n) * (m + 20 * b) ^ 2 - (m + b) ^ 2) / n := by
      simp only [A, B]; field_simp
    rw [e]; exact div_le_div_of_nonneg_right hdrift hn.le
  have hApB : A + B ≤ 3 * m ^ 2 / n := by
    have h1 : A ≤ (m + 20 * b) ^ 2 / n := by
      simp only [A]
      rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hn]
      have : (n - (m + b)) * (m + 20 * b) ^ 2 ≤ n * (m + 20 * b) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      nlinarith
    have h2 : (m + 20 * b) ^ 2 ≤ 1.21 * m ^ 2 := by nlinarith
    have h3 : B ≤ 1.02 * m ^ 2 / n := by
      simp only [B]; rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) hn.le
    have h4 : (m + 20 * b) ^ 2 / n ≤ 1.21 * m ^ 2 / n := div_le_div_of_nonneg_right h2 hn.le
    have h5 : 1.21 * m ^ 2 / n + 1.02 * m ^ 2 / n ≤ 3 * m ^ 2 / n := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith) hn.le
    linarith
  have hlin : 30 * b ^ 2 / n ≤ b / m * (A - B) := by
    calc 30 * b ^ 2 / n = b / m * (30 * m * b / n) := by field_simp
      _ ≤ b / m * (A - B) := mul_le_mul_of_nonneg_left hAB hl0
  have hquad : (b / m) ^ 2 * (A + B) ≤ 3 * b ^ 2 / n := by
    calc (b / m) ^ 2 * (A + B) ≤ (b / m) ^ 2 * (3 * m ^ 2 / n) := mul_le_mul_of_nonneg_left hApB (sq_nonneg _)
      _ = 3 * b ^ 2 / n := by field_simp
  have e27 : -27 * b ^ 2 / n = -(30 * b ^ 2 / n) + 3 * b ^ 2 / n := by ring
  have hK' : -A * (1 - exp (-(b / m))) + B * (exp (b / m) - 1) ≤ -(b / m) * (A - B) + (b / m) ^ 2 * (A + B) := hK
  have eL : -(n - (m + b)) * ((m + 20 * b) / n) ^ 2 * (1 - exp (-(b / m)))
      + (m + b) * ((m + b) / n) * (exp (b / m) - 1) = -A * (1 - exp (-(b / m))) + B * (exp (b / m) - 1) := by
    simp only [A, B]; ring
  rw [eL, e27]
  linarith

/-- **The exponent of the drift phase.** With `J = m + b`, `p = ((m-b)/n)²`, `q = (m-8b)/n`, `λ = b/(2m)`,
`1 ≤ b`, `200b ≤ m` and `m² ≤ n`: `-(n-J)p(1-e^{-λ}) + Jq(e^λ-1) ≤ -(5/4)b²/n`. This uses `drift_low`. -/
lemma KP_bound {m b n : ℝ} (hb : 1 ≤ b) (hbm : 200 * b ≤ m) (hmn : m ^ 2 ≤ n) :
    -(n - (m + b)) * ((m - b) / n) ^ 2 * (1 - exp (-(b / (2 * m))))
      + (m + b) * ((m - 8 * b) / n) * (exp (b / (2 * m)) - 1) ≤ -(5 / 4) * b ^ 2 / n := by
  have hm : 0 < m := by linarith
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hmn
  have hJn : m + b ≤ n := by nlinarith
  set A := (n - (m + b)) * ((m - b) / n) ^ 2
  set B := (m + b) * ((m - 8 * b) / n)
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) (sq_nonneg _)
  have hB0 : 0 ≤ B := mul_nonneg (by linarith) (div_nonneg (by linarith) hn.le)
  have hl0 : 0 ≤ b / (2 * m) := div_nonneg (by linarith) (by linarith)
  have hl1 : b / (2 * m) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hK := K_le hl0 hl1 hA0 hB0
  have hsmall : (m + b) * (m - b) ^ 2 / n ≤ m * b := by
    rw [div_le_iff₀ hn]
    have h2 : (m + b) * (m - b) ^ 2 ≤ m * m ^ 2 := by
      have e : (m + b) * (m - b) ^ 2 = (m ^ 2 - b ^ 2) * (m - b) := by ring
      rw [e, mul_comm m]
      exact mul_le_mul (by nlinarith) (by linarith) (by linarith) (sq_nonneg _)
    have h3 : m * m ^ 2 ≤ m * n := mul_le_mul_of_nonneg_left hmn hm.le
    have h4 : m * n ≤ b * (m * n) := le_mul_of_one_le_left (by positivity) hb
    nlinarith
  have hdrift := drift_low hsmall
  have hAB : 4 * m * b / n ≤ A - B := by
    have e : A - B = ((m - b) ^ 2 - (m + b) * (m - 8 * b) - (m + b) * (m - b) ^ 2 / n) / n := by
      simp only [A, B]; field_simp; ring
    rw [e]; exact div_le_div_of_nonneg_right hdrift hn.le
  have hApB : A + B ≤ 3 * m ^ 2 / n := by
    have h1 : A ≤ (m - b) ^ 2 / n := by
      simp only [A]
      rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hn]
      have : (n - (m + b)) * (m - b) ^ 2 ≤ n * (m - b) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      nlinarith
    have h2 : (m - b) ^ 2 ≤ 1.21 * m ^ 2 := by nlinarith
    have h3 : B ≤ 1.02 * m ^ 2 / n := by
      simp only [B]; rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) hn.le
    have h4 : (m - b) ^ 2 / n ≤ 1.21 * m ^ 2 / n := div_le_div_of_nonneg_right h2 hn.le
    have h5 : 1.21 * m ^ 2 / n + 1.02 * m ^ 2 / n ≤ 3 * m ^ 2 / n := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith) hn.le
    linarith
  have hlin : 2 * b ^ 2 / n ≤ b / (2 * m) * (A - B) := by
    calc 2 * b ^ 2 / n = b / (2 * m) * (4 * m * b / n) := by field_simp; ring
      _ ≤ b / (2 * m) * (A - B) := mul_le_mul_of_nonneg_left hAB hl0
  have hquad : (b / (2 * m)) ^ 2 * (A + B) ≤ 3 / 4 * b ^ 2 / n := by
    calc (b / (2 * m)) ^ 2 * (A + B) ≤ (b / (2 * m)) ^ 2 * (3 * m ^ 2 / n) :=
          mul_le_mul_of_nonneg_left hApB (sq_nonneg _)
      _ = 3 / 4 * b ^ 2 / n := by field_simp; ring
  have e54 : -(5 / 4) * b ^ 2 / n = -(2 * b ^ 2 / n) + 3 / 4 * b ^ 2 / n := by ring
  have eL : -(n - (m + b)) * ((m - b) / n) ^ 2 * (1 - exp (-(b / (2 * m))))
      + (m + b) * ((m - 8 * b) / n) * (exp (b / (2 * m)) - 1)
      = -A * (1 - exp (-(b / (2 * m)))) + B * (exp (b / (2 * m)) - 1) := by
    simp only [A, B]; ring
  rw [eL, e54]
  linarith

end ReportFacts

namespace ReportFacts.TwoChoices

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 2000000 in
/-- **The scalar trial in the proof of Lemma `lem:supportincrement`.** Let `ℓ = log n ≥ 10⁹`, `1 ≤ b`,
`200b ≤ m`, `α²mℓ ≤ b² ≤ 4α²mℓ` with `α = 10⁻⁴`, `2m⁴ ≤ n`, `J = m + b` and `n/m ≤ h ≤ 2n/m`. Then the scalar
chain of Lemma `lem:witness` with the constant schedule `d_t = J`, started at `m - 16b`, reaches `J` within `h`
steps with probability at least `n^{-1/4}`. The proof tilts the birth probability of the states
`j ≥ m - 17b` to `((m+20b)/n)²` (law `Q`), shows `Q(hit) ≥ 1/2` with an exponential supermartingale, and
transfers this to the original kernel by Cauchy–Schwarz, `P(hit) ≥ Q(hit)²/𝔼_P[(dQ/dP)²]`. -/
theorem scalar_hit_lower {m b h : ℕ} (hb1 : (1 : ℝ) ≤ b) (hbm : 200 * (b : ℝ) ≤ m)
    (hb2 : (b : ℝ) ^ 2 ≤ 4 * (1 / 10000) ^ 2 * m * log n)
    (hb2' : (1 / 10000 : ℝ) ^ 2 * m * log n ≤ (b : ℝ) ^ 2) (hℓ : 10 ^ 9 ≤ log n)
    (hmn : 2 * (m : ℝ) ^ 4 ≤ n) (hh1 : (n : ℝ) / m ≤ h) (hh2 : (h : ℝ) ≤ 2 * n / m) :
    (n : ℝ) ^ (-(1 / 4 : ℝ))
      ≤ 1 - avoid (n := n) (m + b) h (fun _ => ((m + b : ℕ) : ℝ)) h (m - 16 * b) := by
  set M : ℝ := (m : ℝ) with hMdef
  set B : ℝ := (b : ℝ) with hBdef
  set N : ℝ := (n : ℝ) with hNdef
  set ℓ := log n with hℓdef
  have hM : 200 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hB0 : 0 < B := by linarith
  have hM2 : M ^ 2 ≤ N := by
    have : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hM2
  have hN8 : 8 * M ^ 2 ≤ N ^ 2 := by
    have h8 : 8 ≤ N := le_trans (by nlinarith) hM2
    calc 8 * M ^ 2 ≤ N * N := mul_le_mul h8 hM2 (sq_nonneg _) hN0.le
      _ = N ^ 2 := by ring
  have hJN : M + B ≤ N := by nlinarith
  have hJn : m + b ≤ n := by
    have h := hJN
    rw [hMdef, hBdef, hNdef] at h
    exact_mod_cast h
  set J := m + b with hJdef
  have hJcast : (J : ℝ) = M + B := by simp [hJdef, hMdef, hBdef]
  have hA : Admissible n J (J : ℝ) := by
    refine ⟨by rw [hJcast]; exact hJN, ?_, ?_, hJn⟩
    · rw [hJcast]; nlinarith
    · have : (1 : ℝ) ≤ J := by rw [hJcast]; linarith
      exact_mod_cast this
  -- The tilt.
  set ψ1 : ℝ := ((M + 20 * B) / N) ^ 2 with hψ1def
  have hψ0 : 0 ≤ ψ1 := sq_nonneg _
  have hψ1 : ψ1 ≤ 1 := by
    rw [hψ1def, div_pow, div_le_one (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have h17 : 17 * b ≤ m := by
    have : (17 * b : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have h16 : 16 * b ≤ m := by omega
  set mq := m - 17 * b with hmqdef
  have hmqcast : (mq : ℝ) = M - 17 * B := by rw [hmqdef, Nat.cast_sub h17]; push_cast; ring
  set k := m - 16 * b with hkdef
  have hkcast : (k : ℝ) = M - 16 * B := by rw [hkdef, Nat.cast_sub h16]; push_cast; ring
  set lam : ℝ := B / M with hlamdef
  have hl : 0 ≤ lam := by positivity
  set K : ℝ := -((n - J : ℕ) : ℝ) * ψ1 * (1 - exp (-lam)) + J * ((J : ℝ) / n) * (exp lam - 1) with hKdef
  have hnJcast : ((n - J : ℕ) : ℝ) = N - (M + B) := by rw [Nat.cast_sub hJn, hJcast]
  have hKle : K ≤ -27 * B ^ 2 / N := by
    have := KQ_bound hb1 hbm hM2
    rw [hKdef, hnJcast, hJcast]
    exact this
  have hK0 : K ≤ 0 := hKle.trans (by
    have : 0 ≤ 27 * B ^ 2 / N := by positivity
    rw [show -27 * B ^ 2 / N = -(27 * B ^ 2 / N) by ring]
    linarith)
  have hstep : ∀ j, mq ≤ j → j < J →
      bexp (qList n J mq ψ1 j) (fun x => exp (-lam * ((x : ℝ) + 0))) ≤ exp (-lam * j) * exp K := by
    intro j hmq hj
    rw [qList_mgf lam hmq]
    have hq := hA.q_mem hj
    exact tilted_step_le hψ0 hψ1 hq.2 (by nlinarith [sq_nonneg ((j : ℝ) / n)]) hl hj.le hJn
  have hmgf := qavoid_mgf hA hψ0 hψ1 hl hK0 hstep h k
  -- The bound under `Q` is at most `1/2`.
  have hbm2 : 10 ≤ B ^ 2 / M := by
    rw [le_div_iff₀ hM0]; nlinarith
  have hhK : (h : ℝ) * K ≤ -27 * B ^ 2 / M := by
    have h1 : (h : ℝ) * K ≤ N / M * K := mul_le_mul_of_nonpos_right hh1 hK0
    have h2 : N / M * K ≤ N / M * (-27 * B ^ 2 / N) := mul_le_mul_of_nonneg_left hKle (by positivity)
    have e : N / M * (-27 * B ^ 2 / N) = -27 * B ^ 2 / M := by field_simp
    linarith
  have ht1 : exp (-(lam * ((k : ℝ) - mq + 1))) ≤ exp (-10) := by
    refine exp_le_exp.2 ?_
    rw [hkcast, hmqcast]
    have : lam * (M - 16 * B - (M - 17 * B) + 1) = B ^ 2 / M + B / M := by rw [hlamdef]; ring
    rw [this]
    have : 0 ≤ B / M := by positivity
    linarith
  have ht2 : exp (lam * ((J : ℝ) - 1 - k) + h * K) ≤ exp (-10) := by
    refine exp_le_exp.2 ?_
    rw [hkcast, hJcast]
    have : lam * (M + B - 1 - (M - 16 * B)) = 17 * (B ^ 2 / M) - B / M := by rw [hlamdef]; ring
    rw [this]
    have e : -27 * B ^ 2 / M = -27 * (B ^ 2 / M) := by ring
    have : 0 ≤ B / M := by positivity
    linarith
  have he10 : exp (-10 : ℝ) ≤ 1 / 4 := by
    have := add_one_le_exp (10 : ℝ)
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith
  have hq_half : qavoid n J mq ψ1 h k ≤ 1 / 2 := by linarith
  -- Cauchy–Schwarz.
  set ρ : ℝ := 1 + 16000 * B ^ 2 / N ^ 2 with hρdef
  have hρ : 1 ≤ ρ := by have : 0 ≤ 16000 * B ^ 2 / N ^ 2 := by positivity
                        linarith
  have htilt : ∀ j, mq ≤ j → j < J → 0 < ((j : ℝ) / n) ^ 2 ∧ ((j : ℝ) / n) ^ 2 < 1 ∧
      1 + (ψ1 - ((j : ℝ) / n) ^ 2) ^ 2 / (((j : ℝ) / n) ^ 2 * (1 - ((j : ℝ) / n) ^ 2)) ≤ ρ := by
    intro j hmq hj
    have hj1 : M - 17 * B ≤ j := by rw [← hmqcast]; exact_mod_cast hmq
    have hj2 : (j : ℝ) ≤ M + B := by rw [← hJcast]; exact_mod_cast hj.le
    exact tilt_ratio hB0 hbm hj1 hj2 hN0 hN8
  have hcs := qavoid_cs (H := h) hA hρ htilt h k
  have hρpow : ρ ^ (n * h) ≤ exp (0.004 * ℓ) := by
    have h1 := one_add_pow_le_exp (x := 16000 * B ^ 2 / N ^ 2) (by positivity) (n * h)
    refine h1.trans (exp_le_exp.2 ?_)
    push_cast
    have e : N * h * (16000 * B ^ 2 / N ^ 2) = 16000 * B ^ 2 / N * h := by field_simp
    rw [e]
    have h2 : 16000 * B ^ 2 / N * h ≤ 16000 * B ^ 2 / N * (2 * N / M) :=
      mul_le_mul_of_nonneg_left hh2 (by positivity)
    have e2 : 16000 * B ^ 2 / N * (2 * N / M) = 32000 * (B ^ 2 / M) := by field_simp; ring
    have h3 : B ^ 2 / M ≤ 4 * (1 / 10000) ^ 2 * ℓ := by
      rw [div_le_iff₀ hM0]; nlinarith
    nlinarith
  have hqa := (qavoid_mem (mq := mq) hA hψ0 hψ1 h k)
  have hsq : 1 / 4 ≤ (1 - qavoid n J mq ψ1 h k) ^ 2 := by nlinarith
  have hfinal : 1 / 4 * exp (-(0.004 * ℓ)) ≤ 1 - avoid (n := n) J h (fun _ => (J : ℝ)) h k := by
    have h1 : 1 / 4 ≤ exp (0.004 * ℓ) * (1 - avoid (n := n) J h (fun _ => (J : ℝ)) h k) := by
      have hav := (avoid_mem (n := n) (J := J) (H := h) (d := fun _ => (J : ℝ)) (fun _ => hA) h k).2
      have := mul_le_mul_of_nonneg_right hρpow (by linarith : (0 : ℝ) ≤ 1 - avoid (n := n) J h (fun _ => (J : ℝ)) h k)
      linarith
    have e : exp (-(0.004 * ℓ)) * exp (0.004 * ℓ) = 1 := by rw [← exp_add]; simp
    have := mul_le_mul_of_nonneg_left h1 (exp_pos (-(0.004 * ℓ))).le
    rw [← mul_assoc, e, one_mul] at this
    linarith
  have hn1024 : (1024 : ℝ) ≤ n := by
    have : (200 : ℝ) ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (by norm_num) hM 4
    norm_num at this
    linarith
  exact (quarter_exp_ge hn1024).trans hfinal

/-- If every group has fewer than `J` holders, then `D ≤ J`: `D` is the mean size of the group of a uniform
agent. -/
lemma collision_le_nat (c : Config n) {J : ℕ} (hc : ∀ i, size n i c < J) : collision n c ≤ J := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  unfold collision
  rw [div_le_iff₀ hn]
  calc ∑ k, (size n k c : ℝ) ^ 2 ≤ ∑ k, (size n k c : ℝ) * J := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hc k).le) (Nat.cast_nonneg _)
    _ = J * n := by rw [← Finset.sum_mul, sum_size n c]; ring

/-- **The drift phase of Lemma `lem:supportincrement`, with the report's constants.** Let group `i` start with
`m` holders, `1 ≤ b`, `200b ≤ m`, `m² ≤ n` and `n/m ≤ h`. With `m̲ = m - b`, `d = m - 8b`, `J = m + b` and
`λ = b/(2m)`, the probability that for all `t ≤ h` both `D_t ≤ m - 8b` and `N_i(t) < m + b` is at most
`2e^{-b²/(2m)}`. -/
theorem drift_phase (c₀ : Config n) (i : Fin n) {m b h : ℕ} (hi : size n i c₀ = m) (hb1 : (1 : ℝ) ≤ b)
    (hbm : 200 * (b : ℝ) ≤ m) (hmn : (m : ℝ) ^ 2 ≤ n) (hh1 : (n : ℝ) / m ≤ h) :
    (chain n c₀).real {ω | ∀ t ≤ h, collision n (ω t) ≤ (m : ℝ) - 8 * b ∧ size n i (ω t) < m + b}
      ≤ 2 * exp (-((b : ℝ) ^ 2 / (2 * m))) := by
  set M : ℝ := (m : ℝ) with hMdef
  set B : ℝ := (b : ℝ) with hBdef
  set N : ℝ := (n : ℝ) with hNdef
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hmn
  have hJN : M + B ≤ N := by nlinarith
  have hJn : m + b ≤ n := by
    have h := hJN
    rw [hMdef, hBdef, hNdef] at h
    exact_mod_cast h
  have hbm' : b ≤ m := by
    have : (b : ℝ) ≤ m := by linarith
    exact_mod_cast this
  set lam : ℝ := B / (2 * M) with hlamdef
  have hl : 0 ≤ lam := by positivity
  set p : ℝ := (((m - b : ℕ) : ℝ) / n) ^ 2 with hpdef
  have hmbcast : ((m - b : ℕ) : ℝ) = M - B := by rw [Nat.cast_sub hbm']
  have hp0 : 0 ≤ p := sq_nonneg _
  have hp1 : p ≤ 1 := by
    rw [hpdef, hmbcast, div_pow, div_le_one (by positivity)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hq : 0 ≤ (M - 8 * B) / N := div_nonneg (by linarith) hN0.le
  set K : ℝ := -((n - (m + b) : ℕ) : ℝ) * p * (1 - exp (-lam)) + ((m + b : ℕ) : ℝ) * ((M - 8 * B) / N)
    * (exp lam - 1) with hKdef
  have hK := drift_step_le (N := n - (m + b)) (J := m + b) hp0 hp1 hq hl
  have hKle : K ≤ -(5 / 4) * B ^ 2 / N := by
    have := KP_bound hb1 hbm hmn
    rw [hKdef, hpdef, hmbcast, Nat.cast_sub hJn]
    push_cast
    exact this
  have hK0 : K ≤ 0 := hKle.trans (by
    have : 0 ≤ 5 / 4 * B ^ 2 / N := by positivity
    rw [show -(5 / 4) * B ^ 2 / N = -(5 / 4 * B ^ 2 / N) by ring]
    linarith)
  have hK' : (1 - p + p * exp (-lam)) ^ (n - (m + b))
      * (1 - (M - 8 * B) / N + (M - 8 * B) / N * exp lam) ^ (m + b) ≤ exp K := hK
  have hsh := support_hit n c₀ i (mlow := m - b) (J := m + b) (h := h) (d := M - 8 * B) hl hJn hK' hK0
  refine hsh.trans ?_
  have hJc : ((m + b : ℕ) : ℝ) = M + B := by push_cast; rfl
  rw [hi, hmbcast, hJc]
  have hhK : (h : ℝ) * K ≤ -(5 / 4) * (B ^ 2 / M) := by
    have h1 : (h : ℝ) * K ≤ N / M * K := mul_le_mul_of_nonpos_right hh1 hK0
    have h2 : N / M * K ≤ N / M * (-(5 / 4) * B ^ 2 / N) := mul_le_mul_of_nonneg_left hKle (by positivity)
    have e : N / M * (-(5 / 4) * B ^ 2 / N) = -(5 / 4) * (B ^ 2 / M) := by field_simp
    linarith
  have e1 : lam * (M - (M - B) + 1) = B ^ 2 / (2 * M) + B / (2 * M) := by rw [hlamdef]; ring
  have e2 : lam * (M + B - 1 - M) = B ^ 2 / (2 * M) - B / (2 * M) := by rw [hlamdef]; ring
  have e3 : B ^ 2 / M = 2 * (B ^ 2 / (2 * M)) := by field_simp
  have hpos : 0 ≤ B / (2 * M) := by positivity
  have hsq : 0 ≤ B ^ 2 / (2 * M) := by positivity
  have f1 : exp (-(lam * ((m : ℝ) - (M - B) + 1))) ≤ exp (-(B ^ 2 / (2 * M))) :=
    exp_le_exp.2 (by rw [show ((m : ℝ) - (M - B) + 1) = M - (M - B) + 1 from rfl, e1]; linarith)
  have f2 : exp (lam * (M + B - 1 - (m : ℝ)) + h * K) ≤ exp (-(B ^ 2 / (2 * M))) :=
    exp_le_exp.2 (by rw [show M + B - 1 - (m : ℝ) = M + B - 1 - M from rfl, e2]; linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- **The high-`D` phase of Lemma `lem:supportincrement`.** Under the hypotheses of `scalar_hit_lower`, from a
start `c` in which every group has fewer than `J = m + b` holders and `D > m - 8b`, no group reaches `J` within
`h` rounds with probability at most `exp(-8n^{3/4}/(17J))`. The groups of size at least `m - 16b` hold at least
`8n/17` agents (`many_near_top`); Lemma `lem:witness` with the schedule `d_t = J` gives each of them its own
chance at least `n^{-1/4}` (`scalar_hit_lower`), and `witness_failure` multiplies these. -/
theorem high_phase (c : Config n) {m b h : ℕ} (hb1 : (1 : ℝ) ≤ b) (hbm : 200 * (b : ℝ) ≤ m)
    (hb2 : (b : ℝ) ^ 2 ≤ 4 * (1 / 10000) ^ 2 * m * log n)
    (hb2' : (1 / 10000 : ℝ) ^ 2 * m * log n ≤ (b : ℝ) ^ 2) (hℓ : 10 ^ 9 ≤ log n)
    (hmn : 2 * (m : ℝ) ^ 4 ≤ n) (hh1 : (n : ℝ) / m ≤ h) (hh2 : (h : ℝ) ≤ 2 * n / m)
    (hD : (m : ℝ) - 8 * b < collision n c) (hlt : ∀ i, size n i c < m + b) :
    (chain n c).real {ω | ∀ k ≤ h, ∀ i, size n i (ω k) < m + b}
      ≤ exp (-(8 * (n : ℝ) ^ (3 / 4 : ℝ) / (17 * ((m : ℝ) + b)))) := by
  classical
  have hM0 : (0 : ℝ) < m := by linarith
  have hB0 : (0 : ℝ) < b := by linarith
  have hN0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hM2 : (m : ℝ) ^ 2 ≤ n := by
    have : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hJn : m + b ≤ n := by
    have : (m : ℝ) + b ≤ n := by nlinarith
    exact_mod_cast this
  set J := m + b with hJdef
  have hJcast : (J : ℝ) = (m : ℝ) + b := by simp [hJdef]
  have hA : Admissible n J (J : ℝ) := by
    refine ⟨by exact_mod_cast hJn, ?_, ?_, hJn⟩
    · rw [hJcast]
      have : (m : ℝ) + b ≤ n := by exact_mod_cast hJn
      nlinarith
    · have : (1 : ℝ) ≤ J := by rw [hJcast]; linarith
      exact_mod_cast this
  have h16 : 16 * b ≤ m := by
    have : (16 * b : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hkcast : ((m - 16 * b : ℕ) : ℝ) = (m : ℝ) - 16 * b := by rw [Nat.cast_sub h16]; push_cast; ring
  set I := Finset.univ.filter (fun i => m - 16 * b ≤ size n i c) with hIdef
  have hw := witness (H := h) (d := fun _ => (J : ℝ)) c (fun _ => hA) I (fun _ => m - 16 * b)
    (fun i hi => (Finset.mem_filter.1 hi).2)
  set P := 1 - avoid (n := n) J h (fun _ => (J : ℝ)) h (m - 16 * b) with hPdef
  have hprod : ∏ i ∈ I, hW (n := n) J h (fun _ => (J : ℝ)) 0 (m - 16 * b) = ∏ i ∈ I, (1 - P) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [hPdef, hW]
  have hsub : {ω : ℕ → Config n | ∀ k ≤ h, ∀ i, size n i (ω k) < J}
      ⊆ {ω | ∀ t ≤ h, (∀ i, size n i (ω t) < J) ∧ collision n (ω t) ≤ (fun _ => (J : ℝ)) t} :=
    fun ω hω t ht => ⟨hω t ht, collision_le_nat (ω t) (hω t ht)⟩
  refine (measureReal_mono hsub).trans (hw.trans ?_)
  rw [hprod]
  have hP := scalar_hit_lower (n := n) hb1 hbm hb2 hb2' hℓ hmn hh1 hh2
  have hP1 : P ≤ 1 := by
    have := (avoid_mem (n := n) (J := J) (H := h) (d := fun _ => (J : ℝ)) (fun _ => hA) h (m - 16 * b)).1
    rw [hPdef]; linarith
  -- The mass near the top.
  have hmass0 := many_near_top (fun i => (size n i c : ℝ)) (n := (n : ℝ)) (m := (m : ℝ)) (b := (b : ℝ)) hN0 hB0 (fun i => Nat.cast_nonneg _)
    (fun i => by have : size n i c + 1 ≤ m + b := hlt i
                 have : ((size n i c : ℕ) : ℝ) + 1 ≤ (m : ℝ) + b := by exact_mod_cast this
                 linarith)
    (sum_size n c) (by unfold collision at hD; linarith)
  have hfilt : Finset.univ.filter (fun i => (m : ℝ) - 16 * b ≤ (size n i c : ℝ)) = I := by
    rw [hIdef]
    refine Finset.filter_congr fun i _ => ?_
    rw [← hkcast, Nat.cast_le]
  rw [hfilt] at hmass0
  have hmass : 8 * (n : ℝ) / 17 ≤ ∑ i ∈ I, (size n i c : ℝ) := by
    rw [show 8 * (n : ℝ) / 17 = 8 / 17 * n by ring]; exact hmass0
  have hJpos : (0 : ℝ) < (m : ℝ) + b := by linarith
  exact witness_failure I (fun i => (size n i c : ℝ)) (fun _ => P) hN0 hJpos hmass
    (fun i _ => by
      have : size n i c + 1 ≤ m + b := hlt i
      have : ((size n i c : ℕ) : ℝ) + 1 ≤ (m : ℝ) + b := by exact_mod_cast this
      linarith)
    (fun i _ => hP) (fun i _ => hP1)

omit [NeZero n] in
/-- `2e^{-x} + e^{-y} ≤ 3n^{-α²/100}` for the two failure terms. -/
lemma final_numbers {M B N ℓ : ℝ} (hℓ : 10 ^ 9 ≤ ℓ) (hℓN : ℓ = log N) (hMℓ : ℓ ≤ M) (hB1 : 1 ≤ B)
    (hBM : B ≤ M) (hb2' : (1 / 10000 : ℝ) ^ 2 * M * ℓ ≤ B ^ 2) (hMN : 2 * M ^ 4 ≤ N) :
    2 * exp (-(B ^ 2 / (2 * M))) + exp (-(8 * N ^ (3 / 4 : ℝ) / (17 * (M + B))))
      ≤ 3 * N ^ (-((1 / 10000 : ℝ) ^ 2 / 100)) := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hN1 : 1 ≤ N := by nlinarith [pow_le_pow_left₀ zero_le_one hM1 4]
  have hN0 : 0 < N := by linarith
  set E := (1 / 10000 : ℝ) ^ 2 / 100 * ℓ with hE
  have hpow : N ^ (-((1 / 10000 : ℝ) ^ 2 / 100)) = exp (-E) := by
    rw [rpow_def_of_pos hN0, ← hℓN, hE]; ring_nf
  rw [hpow]
  have h1 : E ≤ B ^ 2 / (2 * M) := by
    rw [le_div_iff₀ (by linarith)]; rw [hE]; nlinarith
  have hM2 : M ^ 2 ≤ N ^ (3 / 4 : ℝ) := by
    have hs : M ^ 2 ≤ √N := by
      rw [le_sqrt (by positivity) hN0.le]
      nlinarith
    rw [sqrt_eq_rpow] at hs
    exact hs.trans (rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have h2 : E ≤ 8 * N ^ (3 / 4 : ℝ) / (17 * (M + B)) := by
    rw [le_div_iff₀ (by linarith)]
    have : 8 * M ^ 2 ≤ 8 * N ^ (3 / 4 : ℝ) := by linarith
    have hE' : E ≤ M := by rw [hE]; nlinarith
    nlinarith
  have f1 := exp_le_exp.2 (neg_le_neg h1)
  have f2 := exp_le_exp.2 (neg_le_neg h2)
  linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma `lem:supportincrement` (Growth of the largest group), explicit form.** Let `α = 10⁻⁴`,
`log n ≥ 10⁹`, and let the largest group of the start `c` have `m` holders with `log n ≤ m` and `2m⁴ ≤ n`. Put
`b = ⌈α√(m·log n)⌉`. Then some group reaches `m + b` holders within `2⌈n/m⌉` rounds, except with probability at
most `3n^{-α²/100}`. -/
theorem supportincrement_explicit (c : Config n) (hℓ : 10 ^ 9 ≤ log n) (hmℓ : log n ≤ maxSize n c)
    (hmn : 2 * (maxSize n c : ℝ) ^ 4 ≤ n) :
    (chain n c).real {ω | ∀ k ≤ 2 * ⌈(n : ℝ) / maxSize n c⌉₊, ∀ i,
        size n i (ω k) < maxSize n c + incr n (1 / 10000) (maxSize n c)}
      ≤ 3 * (n : ℝ) ^ (-((1 / 10000 : ℝ) ^ 2 / 100)) := by
  classical
  set m := maxSize n c with hmdef
  set b := incr n (1 / 10000) m with hbdef
  set h := ⌈(n : ℝ) / m⌉₊ with hhdef
  set ℓ := log n with hℓdef
  set α : ℝ := 1 / 10000 with hαdef
  have hM : 10 ^ 9 ≤ (m : ℝ) := hℓ.trans hmℓ
  have hM0 : (0 : ℝ) < m := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hN0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  -- The increment.
  have hs1 : ℓ ≤ √((m : ℝ) * ℓ) := by
    rw [le_sqrt hℓ0.le (by positivity)]; nlinarith
  have hs2 : √((m : ℝ) * ℓ) ≤ m := by
    rw [sqrt_le_left hM0.le]; nlinarith
  have hss : √((m : ℝ) * ℓ) ^ 2 = (m : ℝ) * ℓ := sq_sqrt (by positivity)
  have hblo : α * √((m : ℝ) * ℓ) ≤ b := Nat.le_ceil _
  have hbhi : (b : ℝ) < α * √((m : ℝ) * ℓ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hαs : 1 ≤ α * √((m : ℝ) * ℓ) := by rw [hαdef]; nlinarith
  have hb1 : (1 : ℝ) ≤ b := hαs.trans hblo
  have hbm : 200 * (b : ℝ) ≤ m := by rw [hαdef] at hbhi; nlinarith
  have hb2' : α ^ 2 * m * ℓ ≤ (b : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hblo 2
    rw [mul_pow, hss] at this; linarith
  have hb2 : (b : ℝ) ^ 2 ≤ 4 * α ^ 2 * m * ℓ := by
    have h2 : (b : ℝ) ≤ 2 * (α * √((m : ℝ) * ℓ)) := by linarith
    have := pow_le_pow_left₀ (by linarith) h2 2
    rw [mul_pow, mul_pow, hss] at this; linarith
  have hM2 : (m : ℝ) ^ 2 ≤ n := by
    have : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hmN : (m : ℝ) ≤ n := by nlinarith
  have hh1 : (n : ℝ) / m ≤ h := Nat.le_ceil _
  have hh2 : (h : ℝ) ≤ 2 * n / m := by
    have h1 : (h : ℝ) < n / m + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ (n : ℝ) / m := by rw [le_div_iff₀ hM0]; linarith
    have : 2 * (n : ℝ) / m = n / m + n / m := by ring
    linarith
  -- The two phases.
  set d : ℝ := (m : ℝ) - 8 * b with hddef
  let Good : Set (Config n) := {c | ∃ i, m + b ≤ size n i c}
  let Big : Set (Config n) := {c | d < collision n c ∨ ∃ i, m + b ≤ size n i c}
  set δ2 := exp (-(8 * (n : ℝ) ^ (3 / 4 : ℝ) / (17 * ((m : ℝ) + b)))) with hδ2
  have hnotGood : ∀ c' : Config n, c' ∉ Good ↔ ∀ i, size n i c' < m + b := fun c' => by
    simp [Good]
  have hstage : ∀ c' ∈ Big, (chain n c').real {ω | ∀ k ≤ h, ω k ∉ Good} ≤ δ2 := by
    intro c' hc'
    by_cases hg : c' ∈ Good
    · rw [avoid_null n c' hg h]; exact (exp_pos _).le
    · have hlt := (hnotGood c').1 hg
      have hD : d < collision n c' := by
        rcases hc' with hD | hex
        · exact hD
        · exact absurd hex hg
      have hset : {ω : ℕ → Config n | ∀ k ≤ h, ω k ∉ Good} = {ω | ∀ k ≤ h, ∀ i, size n i (ω k) < m + b} := by
        ext ω; simp only [Set.mem_ofPred_eq, hnotGood]
      rw [hset]
      exact high_phase c' hb1 hbm hb2 hb2' hℓ hmn hh1 hh2 hD hlt
  have hres := restart_le n c (Big := Big) (Good := Good) (S := Big) le_rfl h h (exp_pos _).le hstage
  obtain ⟨i₀, hi₀⟩ := exists_size_eq_maxSize n c
  have hdrift := drift_phase c i₀ (h := h) hi₀ hb1 hbm hM2 hh1
  have hsub : {ω : ℕ → Config n | ∀ k ≤ h, ω k ∉ Big}
      ⊆ {ω | ∀ t ≤ h, collision n (ω t) ≤ (m : ℝ) - 8 * b ∧ size n i₀ (ω t) < m + b} := by
    intro ω hω t ht
    have h1 := hω t ht
    simp only [Big, Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_le] at h1
    exact ⟨h1.1, h1.2 i₀⟩
  have hgoal : {ω : ℕ → Config n | ∀ k ≤ 2 * h, ∀ i, size n i (ω k) < m + b}
      = {ω | ∀ k ≤ h + h, ω k ∉ Good} := by
    ext ω; simp only [Set.mem_ofPred_eq, hnotGood, two_mul]
  rw [hgoal]
  refine hres.trans ((add_le_add ((measureReal_mono hsub).trans hdrift) le_rfl).trans ?_)
  exact final_numbers hℓ rfl hmℓ hb1 (by linarith) hb2' hmn

/-- **Lemma `lem:supportincrement`, in the form used by Lemma `lem:largefinish`.** Let `α = 10⁻⁴`,
`log n ≥ 10⁹` and `2A⁴ ≤ n`. Uniformly over starts whose largest group has `m` holders with `log n ≤ m < A`, some
group reaches `m + ⌈α√(m·log n)⌉` holders within `2⌈n/m⌉` rounds, except with probability at most
`3n^{-α²/100}`. This is exactly the hypothesis `hsupp` of `largefinish_first`. -/
theorem supportincrement (hℓ : 10 ^ 9 ≤ log n) {A : ℕ} (hA : 2 * (A : ℝ) ^ 4 ≤ n) :
    ∀ c : Config n, log n ≤ maxSize n c → maxSize n c < A →
      (chain n c).real {ω | ∀ k ≤ 2 * ⌈(n : ℝ) / maxSize n c⌉₊, ∀ i,
        size n i (ω k) < maxSize n c + incr n (1 / 10000) (maxSize n c)}
        ≤ 3 * (n : ℝ) ^ (-((1 / 10000 : ℝ) ^ 2 / 100)) := by
  intro c hmℓ hmA
  refine supportincrement_explicit c hℓ hmℓ ?_
  have : (maxSize n c : ℝ) ≤ A := by exact_mod_cast hmA.le
  have := pow_le_pow_left₀ (Nat.cast_nonneg _) this 4
  linarith

/-- **Lemma `lem:largefinish`, first claim, with Lemma `lem:supportincrement` proved.** This is
`largefinish_first` with its hypothesis `hsupp` discharged by `supportincrement`, for `α = 10⁻⁴`,
`log n ≥ 10⁹` and `2A⁴ ≤ n`. Theorem `thm:completion` (`hcomp`) stays a hypothesis. From a start whose largest
group has `m₀ ≥ log n` holders, there are `K ≤ A` stages and `R ≤ 16n/(α√(m₀ log n))` such that consensus comes
within `R + h` rounds except with probability `K·3n^{-α²/100} + δ_c`. -/
theorem largefinish_first_proved (hℓ : 10 ^ 9 ≤ log n) {A : ℕ} (hA : 2 * (A : ℝ) ^ 4 ≤ n)
    {δc : ℝ} (hδc0 : 0 ≤ δc) (h : ℕ)
    (hcomp : ∀ c : Config n, (∃ i, A ≤ size n i c) →
      (chain n c).real {ω | ∀ k ≤ h, ¬ consensus n (ω k)} ≤ δc)
    (c₀ : Config n) (hm₀ : log n ≤ maxSize n c₀) :
    ∃ K ≤ A, ∃ R : ℕ, (R : ℝ) ≤ 16 * n / ((1 / 10000) * √(maxSize n c₀ * log n)) ∧
      (chain n c₀).real {ω | ∀ k ≤ R + h, ¬ consensus n (ω k)}
        ≤ K * (3 * (n : ℝ) ^ (-((1 / 10000 : ℝ) ^ 2 / 100))) + δc := by
  have hN0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn2 : 2 ≤ n := by
    have h1 := log_le_sub_one_of_pos hN0
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hAn : A ≤ n := by
    rcases Nat.eq_zero_or_pos A with h0 | hpos
    · rw [h0]; exact Nat.zero_le n
    · have h1 : (1 : ℝ) ≤ A := by exact_mod_cast hpos
      have : (A : ℝ) ≤ (A : ℝ) ^ 4 := by
        calc (A : ℝ) = (A : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (A : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      have : (A : ℝ) ≤ n := by linarith
      exact_mod_cast this
  exact largefinish_first n hn2 (by norm_num) (by norm_num) hAn (by positivity) hδc0 h
    (supportincrement hℓ hA) hcomp c₀ hm₀

end ReportFacts.TwoChoices

namespace ReportFacts

open Filter Topology

/-- **The threshold in Lemma `lem:supportincrement` depends only on `C₂`.** For every `C₂ ≥ 0` there is `n₀`
such that for `n ≥ n₀`: `log n ≥ 10⁹`, and every `A ≤ C₂·log²n + 1` (in particular `A = ⌈C₂ log²n⌉`) has
`2A⁴ ≤ n`. These are the size conditions of `supportincrement`. -/
theorem supportincrement_threshold {C₂ : ℝ} (hC : 0 ≤ C₂) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 10 ^ 9 ≤ log n ∧
      ∀ A : ℕ, (A : ℝ) ≤ C₂ * log n ^ 2 + 1 → 2 * (A : ℝ) ^ 4 ≤ n := by
  set ε : ℝ := 1 / (2 * (C₂ + 1) ^ 4) with hε
  have hε0 : 0 < ε := by positivity
  have h1 : ∀ᶠ x : ℝ in atTop, log x ^ 8 / (1 * x + 0) < ε :=
    (tendsto_pow_log_div_mul_add_atTop 1 0 8 one_ne_zero).eventually (gt_mem_nhds hε0)
  have h2 : ∀ᶠ x : ℝ in atTop, 10 ^ 9 ≤ log x := tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have h3 : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  have h := (h1.and (h2.and h3))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨ha, hb, hc⟩ := hn₀ n hn
  refine ⟨hb, fun A hA => ?_⟩
  set L := log (n : ℝ)
  have hL1 : 1 ≤ L := by linarith
  have hA' : (A : ℝ) ≤ (C₂ + 1) * L ^ 2 := by
    have : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    nlinarith
  have h4 : (A : ℝ) ^ 4 ≤ ((C₂ + 1) * L ^ 2) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA' 4
  have h5 : L ^ 8 ≤ ε * n := by
    rw [one_mul, add_zero, div_lt_iff₀ hc] at ha; linarith
  have e : ((C₂ + 1) * L ^ 2) ^ 4 = (C₂ + 1) ^ 4 * L ^ 8 := by ring
  have h6 : 2 * ((C₂ + 1) ^ 4 * L ^ 8) ≤ 2 * ((C₂ + 1) ^ 4 * (ε * n)) := by
    have : 0 ≤ (C₂ + 1) ^ 4 := by positivity
    nlinarith
  have e2 : 2 * ((C₂ + 1) ^ 4 * (ε * n)) = n := by rw [hε]; field_simp
  nlinarith

end ReportFacts

namespace ReportFacts.TwoChoices

/-- **Lemma `lem:supportincrement`, as stated in the report.** Put `α = 10⁻⁴`. For every `C₂ ≥ 0` there is `n₀`
(depending only on `C₂`) such that for `n ≥ n₀` and `A ≤ C₂·log²n + 1` (for example `A = ⌈C₂ log²n⌉`),
uniformly over starts whose largest group has `m` holders with `log n ≤ m < A`, some group reaches
`J = m + b`, `b = ⌈α√(m·log n)⌉`, within `2⌈n/m⌉` rounds, except with probability at most `3n^{-α²/100}`. -/
theorem supportincrement_asymptotic {C₂ : ℝ} (hC : 0 ≤ C₂) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ A : ℕ, (A : ℝ) ≤ C₂ * log n ^ 2 + 1 →
      ∀ c : Config n, log n ≤ maxSize n c → maxSize n c < A →
        (chain n c).real {ω | ∀ k ≤ 2 * ⌈(n : ℝ) / maxSize n c⌉₊, ∀ i,
          size n i (ω k) < maxSize n c + incr n (1 / 10000) (maxSize n c)}
          ≤ 3 * (n : ℝ) ^ (-((1 / 10000 : ℝ) ^ 2 / 100)) := by
  obtain ⟨n₀, hn₀⟩ := supportincrement_threshold hC
  exact ⟨n₀, fun n hn _ A hA => supportincrement (hn₀ n hn).1 ((hn₀ n hn).2 A hA)⟩

end ReportFacts.TwoChoices

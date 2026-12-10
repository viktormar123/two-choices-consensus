import ReportFacts.QUpper.SupportQ
import ReportFacts.QUpper.Completion
import ReportFacts.CompletionFacts
import ReportFacts.TiltAsymp

/-!
# Lemma `lem:largefinish` for the `q`-sample chain, `q ≥ 3`

Restart Lemma `lem:supportincrement` (`supportincrement_q`) in stages from a largest label `m₀ ≥ V log n` until the
maximum reaches `A = ⌈(log n)^5⌉`, then apply `completionQ`.

* `stages_le_q`: the restart induction for any sequence of target sets.
* `largefinish_first_q`: from Lemma `lem:supportincrement` and completion as hypotheses, consensus comes within
  `R + h` rounds except with probability `K·δ + δ_c`, `K ≤ A`, and
  `R ≤ 16·(n^{q-1}/m₀^{q-2})/(α√(m₀ log n))`. Each stage from level `L` costs `2⌈(n/L)^{q-1}⌉ ≤ 4n^{q-1}/(m₀^{q-2}L)`,
  and these costs telescope as for `q = 2` (`stages_sum`).
* `largefinish_uniform_q`: the uniform statement, `a = α²/4`, `α = 1/(10⁴q)`.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace ReportFacts.QSample

open ReportFacts.QUpper

variable (n q : ℕ) [NeZero n] [NeZero q]

/-- **Stages.** If from every start in `G j` the chain enters `G (j+1)` within `len j` rounds except with
probability `δ` (for `j < K`), then from `c₀ ∈ G 0` it enters `G K` within `∑_{j<K} len j` rounds except with
probability `K·δ`. -/
theorem stages_le_q (c₀ : Config n) (G : ℕ → Set (Config n)) (len : ℕ → ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (K : ℕ)
    (hδ : ∀ j < K, ∀ c ∈ G j, (chain n q c).real {ω | ∀ k ≤ len j, ω k ∉ G (j + 1)} ≤ δ)
    (h0 : c₀ ∈ G 0) :
    (chain n q c₀).real {ω | ∀ k ≤ ∑ j ∈ range K, len j, ω k ∉ G K} ≤ K * δ := by
  induction K with
  | zero => rw [range_zero, sum_empty, Nat.cast_zero, zero_mul, avoid_null_q c₀ h0]
  | succ K ih =>
    have h1 : (chain n q c₀).real {ω | ∀ k ≤ (∑ j ∈ range K, len j) + len K, ω k ∉ G (K + 1)}
        ≤ (chain n q c₀).real {ω | ∀ k ≤ ∑ j ∈ range K, len j, ω k ∉ G K} + δ :=
      GChain.restart_le (stepKernel n q) c₀ (Big := G K) (Good := G (K + 1)) (S := G K) le_rfl
        (∑ j ∈ range K, len j) (len K) hδ0 (hδ K (Nat.lt_succ_self K))
    rw [sum_range_succ]
    have := ih fun j hj => hδ j (Nat.lt_succ_of_lt hj)
    push_cast
    linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma `lem:largefinish` at power `q`, first claim**, from Lemma `lem:supportincrement` and completion.

Hypotheses (`ℓ = log n`, `b(m) = ⌈α√(mℓ)⌉`):
* `hsupp`: from every start whose largest label has `m` holders, `ℓ ≤ m < A`, some label reaches `m + b(m)`
  within `2⌈(n/m)^{q-1}⌉` rounds except with probability `δ`;
* `hcomp`: from every start with a label of `A` holders, consensus comes within `h` rounds except with
  probability `δ_c`.

Conclusion: from a start whose largest label has `m₀ ≥ ℓ` holders, there are `K ≤ A` stages and `R` rounds with
`R ≤ 16(n^{q-1}/m₀^{q-2})/(α√(m₀ℓ))` such that consensus comes within `R + h` rounds except with probability
`K·δ + δ_c`. -/
theorem largefinish_first_q (hq : 3 ≤ q) (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {A : ℕ}
    (hAn : A ≤ n) {δ δc : ℝ} (hδ0 : 0 ≤ δ) (hδc0 : 0 ≤ δc) (h : ℕ)
    (hsupp : ∀ c : Config n, log n ≤ mx n c → mx n c < A →
      (chain n q c).real {ω | ∀ k ≤ 2 * ⌈((n : ℝ) / mx n c) ^ (q - 1)⌉₊, ∀ i,
        size n i (ω k) < mx n c + TwoChoices.incr n α (mx n c)} ≤ δ)
    (hcomp : ∀ c : Config n, (∃ i, A ≤ size n i c) →
      (chain n q c).real {ω | ∀ k ≤ h, ¬ TwoChoices.consensus n (ω k)} ≤ δc)
    (c₀ : Config n) (hm₀ : log n ≤ mx n c₀) :
    ∃ K ≤ A, ∃ R : ℕ,
      (R : ℝ) ≤ 16 * ((n : ℝ) ^ (q - 1) / (mx n c₀ : ℝ) ^ (q - 2)) / (α * √(mx n c₀ * log n)) ∧
      (chain n q c₀).real {ω | ∀ k ≤ R + h, ¬ TwoChoices.consensus n (ω k)} ≤ K * δ + δc := by
  classical
  set m₀ := mx n c₀
  set ℓ := log n
  have hℓ : 0 < ℓ := log_pos (by exact_mod_cast hn)
  have hm₀pos : (0 : ℝ) < m₀ := hℓ.trans_le hm₀
  set L := TwoChoices.level n α m₀
  have hLge : ∀ j, (m₀ : ℝ) ≤ L j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      simp only [L, TwoChoices.level]; push_cast
      have := Nat.zero_le (TwoChoices.incr n α (L j))
      linarith [(by exact_mod_cast this : (0 : ℝ) ≤ TwoChoices.incr n α (L j))]
  have hincr_pos : ∀ j, 1 ≤ TwoChoices.incr n α (L j) := fun j => by
    unfold TwoChoices.incr
    refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    rw [Nat.ceil_eq_zero] at h0
    have : 0 < α * √((L j : ℝ) * ℓ) := mul_pos hα (sqrt_pos.2 (mul_pos (hm₀pos.trans_le (hLge j)) hℓ))
    linarith
  have hLsucc : ∀ j, L j + 1 ≤ L (j + 1) := fun j => by
    show L j + 1 ≤ L j + TwoChoices.incr n α (L j); have := hincr_pos j; omega
  have hLj : ∀ j, j ≤ L j := fun j => by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have := hLsucc j; omega
  have hex : ∃ K, A ≤ L K := ⟨A, hLj A⟩
  set K := Nat.find hex
  have hKA : K ≤ A := Nat.find_min' hex (hLj A)
  have hKmin : ∀ j < K, L j < A := fun j hj => by
    have := Nat.find_min hex hj; omega
  let G : ℕ → Set (Config n) := fun j => {c | min (L j) A ≤ mx n c}
  let len : ℕ → ℕ := fun j => 2 * ⌈((n : ℝ) / L j) ^ (q - 1)⌉₊
  have hstage : ∀ j < K, ∀ c ∈ G j, (chain n q c).real {ω | ∀ k ≤ len j, ω k ∉ G (j + 1)} ≤ δ := by
    intro j hj c hc
    by_cases hdone : c ∈ G (j + 1)
    · rw [avoid_null_q c hdone]; exact hδ0
    · simp only [G, Set.mem_ofPred_eq, not_le, lt_min_iff] at hc hdone
      have hLjA := hKmin j hj
      rw [min_eq_left hLjA.le] at hc
      set m := mx n c
      have hmA : m < A := hdone.2
      have hmℓ : ℓ ≤ m := hm₀.trans (le_trans (hLge j) (by exact_mod_cast hc))
      refine le_trans (measureReal_mono (fun ω hω => ?_)) (hsupp c hmℓ hmA)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro k hk i
      have hlen : 2 * ⌈((n : ℝ) / m) ^ (q - 1)⌉₊ ≤ len j := by
        show 2 * ⌈((n : ℝ) / m) ^ (q - 1)⌉₊ ≤ 2 * ⌈((n : ℝ) / L j) ^ (q - 1)⌉₊
        gcongr
        exact_mod_cast (hm₀pos.trans_le (hLge j))
      by_contra hcon
      push Not at hcon
      refine hω k (hk.trans hlen) ?_
      simp only [G, Set.mem_ofPred_eq]
      have h1 : L (j + 1) ≤ m + TwoChoices.incr n α m := by
        show L j + TwoChoices.incr n α (L j) ≤ m + TwoChoices.incr n α m
        exact add_le_add hc (TwoChoices.incr_mono n hα.le hc)
      exact (min_le_left _ _).trans (h1.trans (hcon.trans (TwoChoices.size_le_maxSize n _ i)))
  have hst := stages_le_q n q c₀ G len hδ0 K hstage (by simp [G, L, TwoChoices.level, m₀])
  set R := ∑ j ∈ range K, len j
  refine ⟨K, hKA, R, ?_, ?_⟩
  · set X : ℝ := (n : ℝ) ^ (q - 1) / (m₀ : ℝ) ^ (q - 2) with hX
    have hq1 : q - 1 = (q - 2) + 1 := by omega
    have hterm : ∀ j ∈ range K, (len j : ℝ) ≤ 4 * X / L j := fun j hj => by
      have hLjpos : (0 : ℝ) < L j := hm₀pos.trans_le (hLge j)
      have hLn : (L j : ℝ) ≤ n := by exact_mod_cast ((hKmin j (mem_range.1 hj)).le.trans hAn)
      have h1 : (1 : ℝ) ≤ ((n : ℝ) / L j) ^ (q - 1) :=
        one_le_pow₀ (by rw [le_div_iff₀ hLjpos]; linarith)
      have h2 : (⌈((n : ℝ) / L j) ^ (q - 1)⌉₊ : ℝ) ≤ 2 * ((n : ℝ) / L j) ^ (q - 1) := by
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ ((n : ℝ) / L j) ^ (q - 1)); linarith
      have h3 : ((n : ℝ) / L j) ^ (q - 1) ≤ X / L j := by
        rw [div_pow, hX, div_div, hq1, pow_succ (L j : ℝ)]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm₀pos.le (hLge j) _) hLjpos.le
      show ((2 * ⌈((n : ℝ) / L j) ^ (q - 1)⌉₊ : ℕ) : ℝ) ≤ 4 * X / L j
      push_cast
      rw [mul_div_assoc]; linarith
    have hsum := stages_sum hα hℓ (by positivity : (0 : ℝ) ≤ X) (fun j => (L j : ℝ)) hm₀pos
      (fun j => by
        show (L j : ℝ) + α * √(L j * ℓ) ≤ ((L j + TwoChoices.incr n α (L j) : ℕ) : ℝ)
        push_cast
        have := Nat.le_ceil (α * √((L j : ℝ) * ℓ)); unfold TwoChoices.incr; linarith)
      (fun j => by
        have hLpos : (0 : ℝ) < L j := hm₀pos.trans_le (hLge j)
        have hs : √((L j : ℝ) * ℓ) ≤ L j := by
          rw [sqrt_le_left hLpos.le]; nlinarith [hm₀.trans (hLge j)]
        nlinarith [sqrt_nonneg ((L j : ℝ) * ℓ)]) K
    push_cast [R]
    exact (sum_le_sum hterm).trans hsum
  · have hGK : G K ⊆ {c | ∃ i, A ≤ size n i c} := fun c hc => by
      simp only [G, Set.mem_ofPred_eq] at hc ⊢
      obtain ⟨i, hi⟩ := TwoChoices.exists_size_eq_maxSize n c
      have : A ≤ mx n c := (le_of_eq (min_eq_right (Nat.find_spec hex)).symm).trans hc
      exact ⟨i, this.trans_eq hi.symm⟩
    have h1 : (chain n q c₀).real {ω | ∀ k ≤ R + h, ω k ∉ {c | TwoChoices.consensus n c}}
        ≤ (chain n q c₀).real {ω | ∀ k ≤ R, ω k ∉ G K} + δc :=
      GChain.restart_le (stepKernel n q) c₀ (Big := G K) (Good := {c | TwoChoices.consensus n c})
        (S := {c | ∃ i, A ≤ size n i c}) hGK R h hδc0 (fun c hc => hcomp c hc)
    calc (chain n q c₀).real {ω | ∀ k ≤ R + h, ¬ TwoChoices.consensus n (ω k)}
        = (chain n q c₀).real {ω | ∀ k ≤ R + h, ω k ∉ {c | TwoChoices.consensus n c}} := rfl
      _ ≤ (chain n q c₀).real {ω | ∀ k ≤ R, ω k ∉ G K} + δc := h1
      _ ≤ K * δ + δc := by linarith

end ReportFacts.QSample

namespace ReportFacts.QSample

open ReportFacts.QUpper Filter

/-- `X·x^{-2a} ≤ x^{-a}/2` when `X ≤ x^a/2`. -/
lemma mul_rpow_neg_two_q {x a X : ℝ} (hx : 0 < x) (hX : X ≤ x ^ a / 2) :
    X * x ^ (-(2 * a)) ≤ x ^ (-a) / 2 := by
  have e : x ^ a * x ^ (-(2 * a)) = x ^ (-a) := by rw [← rpow_add hx]; ring_nf
  have h0 : 0 < x ^ (-(2 * a)) := rpow_pos_of_pos hx _
  calc X * x ^ (-(2 * a)) ≤ x ^ a / 2 * x ^ (-(2 * a)) := mul_le_mul_of_nonneg_right hX h0.le
    _ = x ^ (-a) / 2 := by rw [div_mul_eq_mul_div, e]

/-- `n^{-2} ≤ n^{-a}/2` once `2 ≤ n^{2-a}`. -/
lemma inv_sq_le_q {x a : ℝ} (hx : 0 < x) (h : 2 ≤ x ^ (2 - a)) : (x ^ 2)⁻¹ ≤ x ^ (-a) / 2 := by
  have e : x ^ (-a) = x ^ (2 - a) * (x ^ 2)⁻¹ := by
    rw [← rpow_natCast, ← rpow_neg hx.le, ← rpow_add hx]; ring_nf
  rw [e]
  have : 0 < (x ^ 2)⁻¹ := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Lemma `lem:largefinish` for the `q`-sample chain, `q ≥ 3`, uniform over starts.** For every `ε > 0` there
are `V ≥ 1`, `a > 0` and `n₀` such that for `n ≥ n₀` and every start with some label of at least `V·log n`
holders, the probability that no consensus occurs within `⌊ε·(n/log n)^{q-1}⌋` rounds is at most `n^{-a}`.
Here `a = α²/4` with `α = 1/(10⁴q)`. -/
theorem largefinish_uniform_q (q : ℕ) [NeZero q] (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ℝ, 1 ≤ V ∧ ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c : Config n,
      (∃ i, V * log n ≤ size n i c) →
      (chain n q c).real {ω | ∀ k ≤ ⌊ε * (n / log n) ^ (q - 1)⌋₊, ¬ TwoChoices.consensus n (ω k)}
        ≤ (n : ℝ) ^ (-a) := by
  set α : ℝ := 1 / (10000 * q) with hαdef
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := by
    rw [hαdef, div_le_one (by positivity)]; nlinarith
  set a : ℝ := α ^ 2 / 4 with hadef
  have ha0 : 0 < a := by positivity
  have ha1 : a < 2 := by
    have : α ^ 2 ≤ 1 := by nlinarith
    rw [hadef]; linarith
  obtain ⟨nc, hnc⟩ := completionQ q hq (half_pos hε)
  set V := max 1 ((32 / (α * ε)) ^ 2)
  have hV1 : 1 ≤ V := le_max_left _ _
  have hVε : 16 / (α * √V) ≤ ε / 2 := by
    have hsq : 32 / (α * ε) ≤ √V := by
      rw [show 32 / (α * ε) = √((32 / (α * ε)) ^ 2) from (sqrt_sq (by positivity)).symm]
      exact sqrt_le_sqrt (le_max_right _ _)
    have hpos : 0 < √V := sqrt_pos.2 (by linarith)
    rw [div_le_iff₀ (by positivity)]
    have e : 32 / (α * ε) * (α * ε) = 32 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ α * ε)]
  have hlog : ∀ᶠ n : ℕ in atTop, 10 ^ 9 * (q : ℝ) ^ 2 ≤ log n :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have ev : ∀ᶠ n : ℕ in atTop, nc ≤ n ∧ 10 ^ 9 * (q : ℝ) ^ 2 ≤ log n ∧
      log n ^ 20 ≤ 1 / 32 * n ∧ 12 * log n ^ 5 ≤ (n : ℝ) ^ a ∧ 2 * log n ^ 0 ≤ (n : ℝ) ^ (2 - a) :=
    (eventually_ge_atTop nc).and <| hlog.and <| (eventually_log_pow_le 20 (by norm_num)).and <|
      (Tilt.ev_log_pow 12 5 ha0).and (Tilt.ev_log_pow 2 0 (by linarith))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨V, hV1, a, ha0, n₀, fun n hn _ c ⟨i, hi⟩ => ?_⟩
  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := hn₀ n hn
  rw [pow_zero, mul_one] at hn5
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set ℓ := log (n : ℝ) with hℓdef
  have hℓ1 : 1 ≤ ℓ := le_trans (by nlinarith) hn2
  have hℓ0 : 0 < ℓ := by linarith
  -- The completion threshold `A = ⌈ℓ^5⌉`.
  set A := ⌈ℓ ^ 5⌉₊ with hAdef
  have hAge : ℓ ^ 5 ≤ A := Nat.le_ceil _
  have hℓ5 : 1 ≤ ℓ ^ 5 := one_le_pow₀ hℓ1
  have hAle : (A : ℝ) ≤ 2 * ℓ ^ 5 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ ℓ ^ 5); linarith
  have hA1 : (1 : ℝ) ≤ A := hℓ5.trans hAge
  have hA4 : 2 * (A : ℝ) ^ 4 ≤ n := by
    have h1 : (A : ℝ) ^ 4 ≤ (2 * ℓ ^ 5) ^ 4 := pow_le_pow_left₀ (by positivity) hAle 4
    have e : (2 * ℓ ^ 5) ^ 4 = 16 * ℓ ^ 20 := by ring
    linarith
  have hAn : A ≤ n := by
    have : (A : ℝ) ≤ (A : ℝ) ^ 4 := by
      calc (A : ℝ) = (A : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (A : ℝ) ^ 4 := pow_le_pow_right₀ hA1 (by norm_num)
    have : (A : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hn2' : 2 ≤ n := by
    have h1 : (1 : ℝ) ≤ (A : ℝ) ^ 4 := one_le_pow₀ hA1
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  set hc := ⌊ε / 2 * ((n : ℝ) / ℓ) ^ (q - 1)⌋₊ with hhcdef
  have hcomp' : ∀ c' : Config n, (∃ i, A ≤ size n i c') →
      (chain n q c').real {ω | ∀ k ≤ hc, ¬ TwoChoices.consensus n (ω k)} ≤ ((n : ℝ) ^ 2)⁻¹ := by
    intro c' ⟨i', hi'⟩
    have hM : ℓ ^ 5 ≤ mx n c' :=
      hAge.trans (by exact_mod_cast hi'.trans (TwoChoices.size_le_maxSize n c' i'))
    refine le_trans (measureReal_mono ?_) (hnc n hn1 c' hM)
    intro ω hω k hk
    exact hω k (Nat.le_floor hk)
  have hm₀ : V * ℓ ≤ mx n c := hi.trans (by exact_mod_cast TwoChoices.size_le_maxSize n c i)
  have hm₀' : ℓ ≤ mx n c := le_trans (le_mul_of_one_le_left hℓ0.le hV1) hm₀
  have hsupp := supportincrement_q (n := n) (q := q) hq hn2 hA4
  obtain ⟨K, hK, R, hR, hP⟩ := largefinish_first_q n q hq hn2' hα0 hα1 hAn
    (δ := 3 * (n : ℝ) ^ (-((1 / (10000 * q) : ℝ) ^ 2 / 2))) (by positivity) (by positivity) hc hsupp
    hcomp' c hm₀'
  -- The time bound.
  have hRle : (R : ℝ) ≤ ε / 2 * ((n : ℝ) / ℓ) ^ (q - 1) := by
    refine hR.trans ?_
    set m₀ : ℝ := (mx n c : ℝ)
    have hm₀0 : 0 < m₀ := hℓ0.trans_le hm₀'
    have hs : √V * ℓ ≤ √(m₀ * ℓ) := by
      rw [show √V * ℓ = √(V * ℓ * ℓ) by
        rw [sqrt_mul' _ hℓ0.le, sqrt_mul (by linarith) ℓ, mul_assoc, mul_self_sqrt hℓ0.le]]
      exact sqrt_le_sqrt (mul_le_mul_of_nonneg_right hm₀ hℓ0.le)
    have hsV : 0 < √V := sqrt_pos.2 (by linarith)
    have hpow : ℓ ^ (q - 2) ≤ m₀ ^ (q - 2) := pow_le_pow_left₀ hℓ0.le hm₀' _
    have hq1 : q - 1 = (q - 2) + 1 := by omega
    calc 16 * ((n : ℝ) ^ (q - 1) / m₀ ^ (q - 2)) / (α * √(m₀ * ℓ))
        ≤ 16 * ((n : ℝ) ^ (q - 1) / ℓ ^ (q - 2)) / (α * (√V * ℓ)) := by gcongr
      _ = 16 / (α * √V) * ((n : ℝ) / ℓ) ^ (q - 1) := by
          rw [div_pow, hq1, pow_succ ℓ]; field_simp
      _ ≤ ε / 2 * ((n : ℝ) / ℓ) ^ (q - 1) := mul_le_mul_of_nonneg_right hVε (by positivity)
  have hhle : (hc : ℝ) ≤ ε / 2 * ((n : ℝ) / ℓ) ^ (q - 1) := Nat.floor_le (by positivity)
  have hRh : R + hc ≤ ⌊ε * ((n : ℝ) / ℓ) ^ (q - 1)⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    linarith
  refine le_trans (measureReal_mono ?_) (hP.trans ?_)
  · intro ω hω k hk
    exact hω k (hk.trans hRh)
  -- The failure bound.
  have hK' : (K : ℝ) ≤ 2 * ℓ ^ 5 := (by exact_mod_cast hK : (K : ℝ) ≤ A).trans hAle
  have e2 : -((1 / (10000 * q) : ℝ) ^ 2 / 2) = -(2 * a) := by rw [hadef, hαdef]; ring
  rw [e2]
  have hX : 3 * (2 * ℓ ^ 5) ≤ (n : ℝ) ^ a / 2 := by linarith
  have h1 := mul_rpow_neg_two_q hnR hX
  have h2 := inv_sq_le_q hnR hn5
  have hpow : 0 ≤ (n : ℝ) ^ (-(2 * a)) := (rpow_pos_of_pos hnR _).le
  calc K * (3 * (n : ℝ) ^ (-(2 * a))) + ((n : ℝ) ^ 2)⁻¹
      ≤ 3 * (2 * ℓ ^ 5) * (n : ℝ) ^ (-(2 * a)) + ((n : ℝ) ^ 2)⁻¹ := by nlinarith
    _ ≤ (n : ℝ) ^ (-a) / 2 + (n : ℝ) ^ (-a) / 2 := add_le_add h1 h2
    _ = (n : ℝ) ^ (-a) := by ring

end ReportFacts.QSample

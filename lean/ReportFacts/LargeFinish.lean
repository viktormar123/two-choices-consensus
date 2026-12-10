import ReportFacts.Restart
import ReportFacts.CompletionFacts

/-!
# Lemma `lem:largefinish`, first claim: restarting Lemma `lem:supportincrement` in stages

The report's proof: restart Lemma `lem:supportincrement` at each target crossing until the maximum reaches `A`,
then apply Theorem `thm:completion`. The stage costs telescope.

`stages_le` is the restart induction for any sequence of target sets. `largefinish_first` takes
Lemma `lem:supportincrement` (uniform over starts) and Theorem `thm:completion` as hypotheses. It proves
that consensus comes within `∑_j 2⌈n/L_j⌉ + h` rounds except with probability `K·δ + δ_c`, with `K ≤ A` stages,
and that `∑_j 2⌈n/L_j⌉ ≤ 16n/(α√(m₀ log n))`. Here `L_{j+1} = L_j + ⌈α√(L_j log n)⌉` are fixed levels from
`L_0 = m₀`. Since `m ↦ m + b(m)` is increasing, a stage from any maximum `m ≥ L_j` passes `L_{j+1}`.
-/

open MeasureTheory ProbabilityTheory Finset Real

namespace ReportFacts.TwoChoices

variable (n : ℕ) [NeZero n]

/-- A start inside `G` has already visited `G` at time `0`. -/
lemma avoid_null (c : Config n) {G : Set (Config n)} (hc : c ∈ G) (h : ℕ) :
    (chain n c).real {ω | ∀ k ≤ h, ω k ∉ G} = 0 := by
  have hnull : (chain n c) {ω | ∀ k ≤ h, ω k ∉ G} = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (chain_start n c))
    intro h0
    exact hω 0 (Nat.zero_le h) (h0 ▸ hc)
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- **Stages.** If from every start in `G j` the chain enters `G (j+1)` within `len j` rounds except with
probability `δ` (for `j < K`), then from `c₀ ∈ G 0` it enters `G K` within `∑_{j<K} len j` rounds except with
probability `K·δ`. -/
theorem stages_le (c₀ : Config n) (G : ℕ → Set (Config n)) (len : ℕ → ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (K : ℕ)
    (hδ : ∀ j < K, ∀ c ∈ G j, (chain n c).real {ω | ∀ k ≤ len j, ω k ∉ G (j + 1)} ≤ δ)
    (h0 : c₀ ∈ G 0) :
    (chain n c₀).real {ω | ∀ k ≤ ∑ j ∈ range K, len j, ω k ∉ G K} ≤ K * δ := by
  induction K with
  | zero => rw [range_zero, sum_empty, Nat.cast_zero, zero_mul, avoid_null n c₀ h0]
  | succ K ih =>
    have h1 := restart_le n c₀ (Big := G K) (Good := G (K + 1)) (S := G K) le_rfl
      (∑ j ∈ range K, len j) (len K) hδ0 (hδ K (Nat.lt_succ_self K))
    rw [sum_range_succ]
    have := ih fun j hj => hδ j (Nat.lt_succ_of_lt hj)
    push_cast
    linarith

/-- The size of the largest group. -/
def maxSize (c : Config n) : ℕ := univ.sup fun i => size n i c

omit [NeZero n] in
lemma size_le_maxSize (c : Config n) (i : Fin n) : size n i c ≤ maxSize n c :=
  le_sup (f := fun i => size n i c) (mem_univ i)

lemma exists_size_eq_maxSize (c : Config n) : ∃ i, size n i c = maxSize n c := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup univ univ_nonempty fun i => size n i c
  exact ⟨i, hi.symm⟩

/-- The increment `b(m) = ⌈α√(m log n)⌉` of Lemma `lem:supportincrement`. -/
noncomputable def incr (α : ℝ) (m : ℕ) : ℕ := ⌈α * √(m * log n)⌉₊

/-- The levels `L_0 = m₀`, `L_{j+1} = L_j + b(L_j)`. -/
noncomputable def level (α : ℝ) (m₀ : ℕ) : ℕ → ℕ
  | 0 => m₀
  | j + 1 => level α m₀ j + incr n α (level α m₀ j)

omit [NeZero n] in
lemma incr_mono {α : ℝ} (hα : 0 ≤ α) {m m' : ℕ} (h : m ≤ m') : incr n α m ≤ incr n α m' := by
  unfold incr
  gcongr

/-- **Lemma `lem:largefinish`, first claim**, from Lemma `lem:supportincrement` and Theorem `thm:completion`.

Hypotheses (`ℓ = log n`, `b(m) = ⌈α√(m ℓ)⌉`):
* `hsupp` (Lemma `lem:supportincrement`): from every start whose largest group has `m` holders, `ℓ ≤ m < A`,
  some group reaches `m + b(m)` within `2⌈n/m⌉` rounds except with probability `δ`;
* `hcomp` (Theorem `thm:completion`): from every start with a group of `A` holders, consensus comes within `h`
  rounds except with probability `δ_c`.

Conclusion: from a start whose largest group has `m₀ ≥ ℓ` holders, there is a number of stages `K ≤ A` such that
consensus comes within `R + h` rounds except with probability `K·δ + δ_c`, where `R ≤ 16n/(α√(m₀ℓ))`. -/
theorem largefinish_first (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {A : ℕ} (hAn : A ≤ n)
    {δ δc : ℝ} (hδ0 : 0 ≤ δ) (hδc0 : 0 ≤ δc) (h : ℕ)
    (hsupp : ∀ c : Config n, log n ≤ maxSize n c → maxSize n c < A →
      (chain n c).real {ω | ∀ k ≤ 2 * ⌈(n : ℝ) / maxSize n c⌉₊, ∀ i,
        size n i (ω k) < maxSize n c + incr n α (maxSize n c)} ≤ δ)
    (hcomp : ∀ c : Config n, (∃ i, A ≤ size n i c) →
      (chain n c).real {ω | ∀ k ≤ h, ¬ consensus n (ω k)} ≤ δc)
    (c₀ : Config n) (hm₀ : log n ≤ maxSize n c₀) :
    ∃ K ≤ A, ∃ R : ℕ, (R : ℝ) ≤ 16 * n / (α * √(maxSize n c₀ * log n)) ∧
      (chain n c₀).real {ω | ∀ k ≤ R + h, ¬ consensus n (ω k)} ≤ K * δ + δc := by
  classical
  set m₀ := maxSize n c₀
  set ℓ := log n
  have hℓ : 0 < ℓ := log_pos (by exact_mod_cast hn)
  have hm₀pos : (0 : ℝ) < m₀ := hℓ.trans_le hm₀
  set L := level n α m₀
  -- Each level step is at least `α√(L ℓ) > 0`, hence at least `1`.
  have hLge : ∀ j, (m₀ : ℝ) ≤ L j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => simp only [L, level]; push_cast; have := Nat.zero_le (incr n α (L j)); linarith [
        (by exact_mod_cast this : (0 : ℝ) ≤ incr n α (L j))]
  have hincr_pos : ∀ j, 1 ≤ incr n α (L j) := fun j => by
    unfold incr
    refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    rw [Nat.ceil_eq_zero] at h0
    have : 0 < α * √((L j : ℝ) * ℓ) := mul_pos hα (sqrt_pos.2 (mul_pos (hm₀pos.trans_le (hLge j)) hℓ))
    linarith
  have hLsucc : ∀ j, L j + 1 ≤ L (j + 1) := fun j => by
    show L j + 1 ≤ L j + incr n α (L j); have := hincr_pos j; omega
  have hLj : ∀ j, j ≤ L j := fun j => by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have := hLsucc j; omega
  have hex : ∃ K, A ≤ L K := ⟨A, hLj A⟩
  set K := Nat.find hex
  have hKA : K ≤ A := Nat.find_min' hex (hLj A)
  have hKmin : ∀ j < K, L j < A := fun j hj => by
    have := Nat.find_min hex hj; omega
  -- Stage sets, capped at `A`.
  let G : ℕ → Set (Config n) := fun j => {c | min (L j) A ≤ maxSize n c}
  let len : ℕ → ℕ := fun j => 2 * ⌈(n : ℝ) / L j⌉₊
  have hstage : ∀ j < K, ∀ c ∈ G j, (chain n c).real {ω | ∀ k ≤ len j, ω k ∉ G (j + 1)} ≤ δ := by
    intro j hj c hc
    by_cases hdone : c ∈ G (j + 1)
    · rw [avoid_null n c hdone]; exact hδ0
    · simp only [G, Set.mem_ofPred_eq, not_le, lt_min_iff] at hc hdone
      have hLjA := hKmin j hj
      rw [min_eq_left hLjA.le] at hc
      set m := maxSize n c
      have hmA : m < A := hdone.2
      have hmℓ : ℓ ≤ m := hm₀.trans (le_trans (hLge j) (by exact_mod_cast hc))
      refine le_trans (measureReal_mono (fun ω hω => ?_)) (hsupp c hmℓ hmA)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      intro k hk i
      have hlen : 2 * ⌈(n : ℝ) / m⌉₊ ≤ len j := by
        show 2 * ⌈(n : ℝ) / m⌉₊ ≤ 2 * ⌈(n : ℝ) / L j⌉₊
        gcongr
        exact_mod_cast (hm₀pos.trans_le (hLge j))
      by_contra hcon
      push Not at hcon
      refine hω k (hk.trans hlen) ?_
      simp only [G, Set.mem_ofPred_eq]
      have h1 : L (j + 1) ≤ m + incr n α m := by
        show L j + incr n α (L j) ≤ m + incr n α m
        exact add_le_add hc (incr_mono n hα.le hc)
      exact (min_le_left _ _).trans (h1.trans (hcon.trans (size_le_maxSize n _ i)))
  have hst := stages_le n c₀ G len hδ0 K hstage (by simp [G, L, level, m₀])
  set R := ∑ j ∈ range K, len j
  refine ⟨K, hKA, R, ?_, ?_⟩
  · -- `2⌈n/L⌉ ≤ 4n/L` since `L < A ≤ n`, and the telescoping sum.
    have hterm : ∀ j ∈ range K, (len j : ℝ) ≤ 4 * n / L j := fun j hj => by
      have hLjpos : (0 : ℝ) < L j := hm₀pos.trans_le (hLge j)
      have hLn : (L j : ℝ) ≤ n := by exact_mod_cast ((hKmin j (mem_range.1 hj)).le.trans hAn)
      have h1 : (1 : ℝ) ≤ n / L j := by rw [le_div_iff₀ hLjpos]; linarith
      have h2 : (⌈(n : ℝ) / L j⌉₊ : ℝ) ≤ 2 * (n / L j) := by
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ n / L j); linarith
      show ((2 * ⌈(n : ℝ) / L j⌉₊ : ℕ) : ℝ) ≤ 4 * n / L j
      push_cast
      rw [mul_div_assoc]; linarith
    have hsum := stages_sum hα hℓ (Nat.cast_nonneg n) (fun j => (L j : ℝ)) hm₀pos
      (fun j => by
        show (L j : ℝ) + α * √(L j * ℓ) ≤ ((L j + incr n α (L j) : ℕ) : ℝ)
        push_cast
        have := Nat.le_ceil (α * √((L j : ℝ) * ℓ)); unfold incr; linarith)
      (fun j => by
        have hLpos : (0 : ℝ) < L j := hm₀pos.trans_le (hLge j)
        have hs : √((L j : ℝ) * ℓ) ≤ L j := by
          rw [sqrt_le_left hLpos.le]; nlinarith [hm₀.trans (hLge j)]
        nlinarith [sqrt_nonneg ((L j : ℝ) * ℓ)]) K
    push_cast [R]
    exact (sum_le_sum hterm).trans hsum
  · -- Restart `thm:completion` at the first visit to `G K`.
    have hGK : G K ⊆ {c | ∃ i, A ≤ size n i c} := fun c hc => by
      simp only [G, Set.mem_ofPred_eq] at hc ⊢
      obtain ⟨i, hi⟩ := exists_size_eq_maxSize n c
      exact ⟨i, hi ▸ (le_of_eq (min_eq_right (Nat.find_spec hex)).symm).trans hc⟩
    have h1 := restart_le n c₀ (Big := G K) (Good := {c | consensus n c}) (S := {c | ∃ i, A ≤ size n i c})
      hGK R h hδc0 (fun c hc => hcomp c hc)
    calc (chain n c₀).real {ω | ∀ k ≤ R + h, ¬ consensus n (ω k)}
        = (chain n c₀).real {ω | ∀ k ≤ R + h, ω k ∉ {c | consensus n c}} := rfl
      _ ≤ (chain n c₀).real {ω | ∀ k ≤ R, ω k ∉ G K} + δc := h1
      _ ≤ K * δ + δc := by linarith

end ReportFacts.TwoChoices

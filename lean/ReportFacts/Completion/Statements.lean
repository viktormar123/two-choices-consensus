import ReportFacts.MainAux2

/-!
# Statements for the proof of `ReportFacts.Main.Completion`

See `COMPLETION_BLUEPRINT.md` for the mathematics. Each `*_stmt` below is one lemma of the blueprint, stated
against the real definitions (`chain`, `size`, `maxSize`, `collision`, `consensus`, `gmean`, `lp`). A statement
`X_of_stmt` is a *combination step*: an implication from other statements to `X_stmt`, to be proved by an agent
who may assume only the listed statements (plus anything already proved in `ReportFacts`).

The assembly (`Assembly.lean`) proves `∃ C₀, 0 < C₀ ∧ Completion C₀` from these statements, fully proved.

Route: Phase A (D'Archivio's balancing for one fixed largest group) brings `D ≥ M₀/4` within `O(n/M₀)` rounds;
Phase B is a chain of `D`-stages, each multiplying `D` by `1.01` within `O(n log n/x)` rounds, so the stage times
sum geometrically to `O(n log n/M₀)`. Inside a stage `D ∈ [0.99x, 1.01x)`, so every threshold is a fixed number.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.CompletionProof

open TwoChoices

/-! ## Shared definitions -/

/-- `D` lies in the window of the stage at level `x`: `0.99x ≤ D < 1.01x`. -/
def inRange (n : ℕ) (x : ℝ) (c : Config n) : Prop :=
  0.99 * x ≤ collision n c ∧ collision n c < 1.01 * x

/-- Both groups `i, j` are in `(0.9x, 2x)` and `D` is in the window of level `x`. -/
def pairSet (n : ℕ) (x : ℝ) (i j : Fin n) : Set (Config n) :=
  {c | 0.9 * x < (size n i c : ℝ) ∧ 0.9 * x < (size n j c : ℝ) ∧ (size n i c : ℝ) < 2 * x ∧
    (size n j c : ℝ) < 2 * x ∧ inRange n x c}

/-- The bias `δ = N_i - N_j`. -/
noncomputable def bias (n : ℕ) (i j : Fin n) (c : Config n) : ℝ := (size n i c : ℝ) - size n j c

/-- A weighted count `S_w(c) = ∑_k w_k N_k(c)`. -/
noncomputable def wsum (n : ℕ) (c : Config n) (w : Fin n → ℝ) : ℝ := ∑ k, w k * size n k c

/-- Its one-round mean `m_w(c) = ∑_v ∑_k p_{v,k} w_k`. -/
noncomputable def wmean (n : ℕ) (c : Config n) (w : Fin n → ℝ) : ℝ := ∑ v, ∑ k, lp n c v k * w k

/-- Its one-round variance `V_w(c) = ∑_v (∑_k p_{v,k} w_k² - (∑_k p_{v,k} w_k)²)`. -/
noncomputable def wvar (n : ℕ) (c : Config n) (w : Fin n → ℝ) : ℝ :=
  ∑ v, (∑ k, lp n c v k * w k ^ 2 - (∑ k, lp n c v k * w k) ^ 2)

/-- The weights `e_i - e_j` of the bias. -/
def pairW {n : ℕ} (i j : Fin n) : Fin n → ℝ := fun k => if k = i then 1 else if k = j then -1 else 0

/-- Tangent-line weights `w_k = 2 a_k / n`, `a_k = gmean_k`. -/
noncomputable def tw (n : ℕ) (c : Config n) : Fin n → ℝ := fun k => 2 * gmean n k c / n

/-- Tangent-line constant `∑_k a_k² / n`. -/
noncomputable def tconst (n : ℕ) (c : Config n) : ℝ := (∑ k, gmean n k c ^ 2) / n

/-- The sign-corrected bias `s·δ(c')` with `s = sign δ(c)`. -/
noncomputable def sbias (n : ℕ) (i j : Fin n) (c c' : Config n) : ℝ :=
  if 0 < bias n i j c then bias n i j c' else -bias n i j c'

/-! ## Deterministic and one-round facts (Wave 1) -/

/-- **D1.** `D ≥ n` iff consensus. -/
def ConsIff_stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (c : Config n), (n : ℝ) ≤ collision n c ↔ consensus n c

/-- **D2.** If every pair of opinions has an empty member, there is consensus. -/
def ConsOfPairs_stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (c : Config n),
    (∀ i j : Fin n, i ≠ j → size n i c = 0 ∨ size n j c = 0) → consensus n c

/-- **F1.** `gmean_k = N_k (1 + (N_k - D)/n)`. -/
def GmeanEq_stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (k : Fin n) (c : Config n),
    gmean n k c = size n k c * (1 + ((size n k c : ℝ) - collision n c) / n)

/-- **W1.** One-round mean of a weighted count. -/
def WeightedMean_stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (c : Config n) (w : Fin n → ℝ),
    ∫ σ, wsum n (update n c σ) w ∂(sampleLaw n) = wmean n c w

/-- **W2.** One-round variance of a weighted count (independent agents). -/
def WeightedVar_stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (c : Config n) (w : Fin n → ℝ),
    ∫ σ, (wsum n (update n c σ) w - wmean n c w) ^ 2 ∂(sampleLaw n) = wvar n c w

/-- **W3.** Bernstein moment generating bound of a weighted count, both signs. -/
def WeightedMgf_stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (c : Config n) (w : Fin n → ℝ) (B : ℝ), (∀ k, |w k| ≤ B) →
    ∀ l s : ℝ, 0 ≤ l → l * (2 * B) < 3 → s ^ 2 = 1 →
      ∫ σ, exp (l * (s * (wsum n (update n c σ) w - wmean n c w))) ∂(sampleLaw n)
        ≤ exp (wvar n c w * bernsteinG (2 * B) l)

/-- **F3.** Tangent-line lower bound for `D` (replaces negative association). -/
def Tangent_stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (c : Config n),
    (∀ σ, wsum n (update n c σ) (tw n c) - tconst n c ≤ collision n (update n c σ)) ∧
    collision n c ≤ wmean n c (tw n c) - tconst n c ∧
    wvar n c (tw n c) ≤ 16 * collision n c ^ 2 / n ∧
    ∀ k, |tw n c k| ≤ 4

/-- **F2.** Variance of the bias on the pair set. -/
def PairVar_stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (x : ℝ) (i j : Fin n), i ≠ j → ∀ c ∈ pairSet n x i j,
    1e-5 * x ^ 2 / n ≤ wvar n c (pairW i j) ∧ wvar n c (pairW i j) ≤ 25 * x ^ 2 / n

/-- **I4.** Tail second moment from a two-sided Bernstein mgf bound (generic). -/
def TailMoment_stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Ω → ℝ) (K M V l a : ℝ),
    Measurable ξ → (∀ ω, |ξ ω| ≤ K) → 0 < l → 0 < M → 2 * l * M < 3 →
    ∫ ω, exp (2 * l * ξ ω) ∂μ ≤ exp (V * bernsteinG M (2 * l)) →
    ∫ ω, exp (2 * l * (-ξ ω)) ∂μ ≤ exp (V * bernsteinG M (2 * l)) →
    ∫ ω, {ω | a ≤ |ξ ω|}.indicator (fun ω => ξ ω ^ 2) ω ∂μ
      ≤ 4 / l ^ 2 * exp (-(l * a) + V * bernsteinG M (2 * l))

/-! ## Generic chain tools (Wave 1) -/

/-- **I2.** Bernstein/Freedman maximal inequality with a deterministic, time-dependent variance (generalizes
`bernstein_maximal_stopped`, whose `H·V` becomes `∑_{t<H} V_t`). -/
def VarBernstein_stmt : Prop :=
  ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (𝒢 : Filtration ℕ m0)
    (M B : ℝ) (V : ℕ → ℝ), 0 < M → (∀ t, 0 < V t) →
    ∀ X : ℕ → Ω → ℝ, (∀ t, StronglyMeasurable[𝒢 t] (X t)) → (∀ ω, X 0 ω = 0) →
    (∀ t ω, X (t + 1) ω - X t ω ≤ B) →
    ∀ τ : Ω → ℕ∞, (∀ t : ℕ, MeasurableSet[𝒢 t] {ω | (t : ℕ∞) < τ ω}) →
    (∀ (t : ℕ) (l : ℝ), 0 ≤ l → l * M < 3 → ∀ᵐ ω ∂μ, (t : ℕ∞) < τ ω →
      μ[fun ω => exp (l * (X (t + 1) ω - X t ω)) | 𝒢 t] ω ≤ exp (V t * bernsteinG M l)) →
    ∀ v : ℝ, 0 < v → ∀ H : ℕ, 1 ≤ H →
      μ.real {ω | ∃ t : ℕ, t ≤ H ∧ (t : ℕ∞) ≤ τ ω ∧ v ≤ X t ω}
        ≤ exp (-(v ^ 2 / (2 * ((∑ t ∈ Finset.range H, V t) + M * v / 3))))

/-- **I3b.** Window iteration: a one-window contraction of `F` on the stay-in-`A` event iterates. -/
def WindowIter_stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (A : Set (Config n)) (F : Config n → ℝ) (W : ℕ) (ν : ℝ), 0 ≤ ν → (∀ c, 0 ≤ F c) →
    (∀ c ∈ A, ∫ ω, {ω : ℕ → Config n | ∀ s ≤ W, ω s ∈ A}.indicator (fun ω => F (ω W)) ω ∂(chain n c)
      ≤ ν * F c) →
    ∀ (c₀ : Config n) (m : ℕ),
      ∫ ω, {ω : ℕ → Config n | ∀ s ≤ m * W, ω s ∈ A}.indicator (fun ω => F (ω (m * W))) ω ∂(chain n c₀)
        ≤ ν ^ m * F c₀

/-- **I3c.** An extinct opinion stays extinct. -/
def Absorb_stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (c₀ : Config n) (k : Fin n),
    ∀ᵐ ω ∂(chain n c₀), ∀ t s : ℕ, t ≤ s → size n k (ω t) = 0 → size n k (ω s) = 0

/-! ## Probabilistic lemmas -/

/-- **L1 (Phase A block, D'Archivio's quick-balance for one fixed group).** From a start whose largest group has
at least `x ≥ M₀` holders (or with `D ≥ M₀/4` already), within `⌈16n/x⌉` rounds some group reaches `2x` or
`D ≥ M₀/4`, except with probability `n^{-7}`. -/
def PhaseA_stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ M₀ x : ℝ, C * log n ^ 2 ≤ M₀ → M₀ ≤ x →
    ∀ c : Config n, (x ≤ maxSize n c ∨ M₀ / 4 ≤ collision n c) →
      (chain n c).real {ω | ∀ k ≤ ⌈16 * n / x⌉₊,
        (maxSize n (ω k) : ℝ) < 2 * x ∧ collision n (ω k) < M₀ / 4} ≤ ((n : ℝ) ^ 7)⁻¹

/-- **L3 (`D` does not fall below `0.99x` before reaching `1.01x`).** For every horizon constant `A`. -/
def DLow_stmt : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ x : ℝ, C * log n ^ 2 ≤ x →
    ∀ c : Config n, x ≤ collision n c →
      (chain n c).real {ω | ∃ t ≤ ⌈A * n * log n / x⌉₊,
        collision n (ω t) < 0.99 * x ∧ ∀ s < t, collision n (ω s) < 1.01 * x} ≤ ((n : ℝ) ^ 7)⁻¹

/-- **L4 (a weak opinion vanishes while `D` stays in the window).** -/
def Vanish_stmt : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ x : ℝ, C * log n ^ 2 ≤ x →
    ∀ (j : Fin n) (c : Config n), (size n j c : ℝ) ≤ 0.9 * x →
      (chain n c).real {ω | 0 < size n j (ω ⌈A * n * log n / x⌉₊) ∧
        ∀ k ≤ ⌈A * n * log n / x⌉₊, inRange n x (ω k)} ≤ ((n : ℝ) ^ 7)⁻¹

/-- **L5 (a group of size `≥ 2x` pushes `D` out of the window).** -/
def BigGroup_stmt : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ x : ℝ, C * log n ^ 2 ≤ x →
    ∀ (i : Fin n) (c : Config n), 2 * x ≤ (size n i c : ℝ) →
      (chain n c).real {ω | ∀ k ≤ ⌈A * n * log n / x⌉₊, inRange n x (ω k)} ≤ ((n : ℝ) ^ 7)⁻¹

/-- **L6 (escape with constant probability from a small bias).** -/
def PairEscape_stmt : Prop :=
  ∃ Wc : ℝ, 0 < Wc ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ x : ℝ, C * log n ^ 2 ≤ x →
    ∀ i j : Fin n, i ≠ j → ∀ c ∈ pairSet n x i j,
      (chain n c).real {ω | ∀ k ≤ ⌈Wc * n / x⌉₊,
        ω k ∈ pairSet n x i j ∧ bias n i j (ω k) ^ 2 < 4000 * x} ≤ 1 / 2

/-- **L7 (normalized multiplicative growth of the bias; window-length free).** -/
def PairGrow_stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (x : ℝ) (i j : Fin n), i ≠ j → ∀ c ∈ pairSet n x i j, bias n i j c ≠ 0 →
    ∀ H : ℕ, (chain n c).real {ω | ∃ t ≤ H, (∀ r ≤ t, ω r ∈ pairSet n x i j) ∧
        sbias n i j c (ω t) < |bias n i j c| / 2 * (1 + 0.79 * x / n) ^ t}
      ≤ exp (-(bias n i j c ^ 2 / (131 * x)))

/-- **L8 (a pair cannot stay balanced and strong for `A n log n/x` rounds).** -/
def PairBreak_stmt : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ x : ℝ, C * log n ^ 2 ≤ x →
    ∀ i j : Fin n, i ≠ j → ∀ c : Config n,
      (chain n c).real {ω | ∀ k ≤ ⌈A * n * log n / x⌉₊, ω k ∈ pairSet n x i j} ≤ ((n : ℝ) ^ 7)⁻¹

/-- **L9 (one `D`-stage).** From `D ≥ x`, within `⌈A n log n/x⌉` rounds `D ≥ min(1.01x, n)`, except with
probability `n^{-4}`. -/
def Stage_stmt : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ x : ℝ, C * log n ^ 2 ≤ x →
    ∀ c : Config n, x ≤ collision n c →
      (chain n c).real {ω | ∀ k ≤ ⌈A * n * log n / x⌉₊, collision n (ω k) < min (1.01 * x) n}
        ≤ ((n : ℝ) ^ 4)⁻¹

/-! ## Combination steps (implications to be proved) -/

def PhaseA_of_stmt : Prop := GmeanEq_stmt → PhaseA_stmt

def DLow_of_stmt : Prop := WeightedMgf_stmt → Tangent_stmt → DLow_stmt

def Vanish_of_stmt : Prop := GmeanEq_stmt → Vanish_stmt

def BigGroup_of_stmt : Prop := GmeanEq_stmt → BigGroup_stmt

def PairEscape_of_stmt : Prop :=
  GmeanEq_stmt → WeightedMean_stmt → WeightedVar_stmt → WeightedMgf_stmt → PairVar_stmt →
    TailMoment_stmt → PairEscape_stmt

def PairGrow_of_stmt : Prop :=
  GmeanEq_stmt → WeightedMean_stmt → WeightedMgf_stmt → PairVar_stmt → VarBernstein_stmt → PairGrow_stmt

def PairBreak_of_stmt : Prop := PairEscape_stmt → PairGrow_stmt → WindowIter_stmt → PairBreak_stmt

def Stage_of_stmt : Prop :=
  ConsIff_stmt → ConsOfPairs_stmt → Absorb_stmt → DLow_stmt → Vanish_stmt → BigGroup_stmt →
    PairBreak_stmt → Stage_stmt

end ReportFacts.CompletionProof

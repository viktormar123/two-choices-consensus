import ReportFacts.MainAux1

/-!
# Theorem `thm:completion` as a hypothesis, and Lemma `lem:largefinish` in uniform form

`Completion C₀` is Theorem `thm:completion` (D'Archivio, Theorem 5.1 of the arXiv version), as the report quotes
it: from any start whose largest group has `M ≥ C₀ log² n` holders, consensus follows within `C₀·n log n/M` rounds
with probability at least `1 - n^{-2}`. It is stated for all `n` above some threshold `n₀`, which is the weakest
reading of the quoted asymptotic statement. It is never proved here; the main theorems take it as a hypothesis.

`largefinish_uniform` is the first claim of Lemma `lem:largefinish`: for every `ε > 0` there is `V_ε` such that,
uniformly over starts with a group of at least `V_ε log n` holders, consensus comes within `ε·n/log n` rounds
except with probability `n^{-a}`, `a = α²/200`, `α = 10⁻⁴`. It discharges Lemma `lem:supportincrement` by
`largefinish_first_proved` and keeps only `Completion` as a hypothesis.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.Main

open TwoChoices

/-- **Theorem `thm:completion`** (D'Archivio), as quoted in the report, for all `n ≥ n₀`: from any start whose
largest group has `M ≥ C₀·log² n` holders, the probability that no consensus occurs at any time
`k ≤ C₀·n·log n/M` is at most `n^{-2}`. -/
def Completion (C₀ : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c : Config n, C₀ * log n ^ 2 ≤ maxSize n c →
    (chain n c).real {ω | ∀ k : ℕ, (k : ℝ) ≤ C₀ * n * log n / maxSize n c → ¬ consensus n (ω k)}
      ≤ ((n : ℝ) ^ 2)⁻¹

/-- The exponent `a = α²/200` with `α = 10⁻⁴`, half the exponent of Lemma `lem:supportincrement`. -/
noncomputable def aLF : ℝ := (1 / 10000 : ℝ) ^ 2 / 200

lemma aLF_pos : 0 < aLF := by unfold aLF; norm_num

/-- `X·x^{-2a} ≤ x^{-a}/2` when `X ≤ x^a/2`. -/
lemma mul_rpow_neg_two {x a X : ℝ} (hx : 0 < x) (hX : X ≤ x ^ a / 2) :
    X * x ^ (-(2 * a)) ≤ x ^ (-a) / 2 := by
  have e : x ^ a * x ^ (-(2 * a)) = x ^ (-a) := by rw [← rpow_add hx]; ring_nf
  have h0 : 0 < x ^ (-(2 * a)) := rpow_pos_of_pos hx _
  calc X * x ^ (-(2 * a)) ≤ x ^ a / 2 * x ^ (-(2 * a)) := mul_le_mul_of_nonneg_right hX h0.le
    _ = x ^ (-a) / 2 := by rw [div_mul_eq_mul_div, e]

/-- `n^{-2} ≤ n^{-a}/2` once `2 ≤ n^{2-a}`. -/
lemma inv_sq_le {x a : ℝ} (hx : 0 < x) (h : 2 ≤ x ^ (2 - a)) : (x ^ 2)⁻¹ ≤ x ^ (-a) / 2 := by
  have e : x ^ (-a) = x ^ (2 - a) * (x ^ 2)⁻¹ := by
    rw [← rpow_natCast, ← rpow_neg hx.le, ← rpow_add hx]; ring_nf
  rw [e]
  have : 0 < (x ^ 2)⁻¹ := by positivity
  nlinarith

/-- **Lemma `lem:largefinish`, first claim, uniform over starts.** Assume Theorem `thm:completion` for some
constant. For every `ε > 0` there are `V ≥ 1` and `n₀` such that for `n ≥ n₀` and every start with some group of at
least `V·log n` holders, the probability that no consensus occurs within `⌊ε·n/log n⌋` rounds is at most `n^{-a}`,
`a = α²/200`. -/
theorem largefinish_uniform (hcomp : ∃ C₀, 0 < C₀ ∧ Completion C₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ℝ, 1 ≤ V ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c : Config n, (∃ i, V * log n ≤ size n i c) →
      (chain n c).real {ω | ∀ k ≤ ⌊ε * n / log n⌋₊, ¬ consensus n (ω k)} ≤ (n : ℝ) ^ (-aLF) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := hcomp
  set α : ℝ := 1 / 10000 with hα
  have hα0 : 0 < α := by norm_num
  set C₂ := max C₀ (2 * C₀ / ε)
  have hC₂0 : 0 < C₂ := hC₀pos.trans_le (le_max_left _ _)
  have hC₂ε : C₀ / C₂ ≤ ε / 2 := by
    rw [div_le_iff₀ hC₂0]
    have := le_max_right C₀ (2 * C₀ / ε)
    have e : ε / 2 * (2 * C₀ / ε) = C₀ := by field_simp
    nlinarith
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
  obtain ⟨nc, hnc⟩ := hC₀
  obtain ⟨ns, hns⟩ := supportincrement_threshold hC₂0.le
  have ev : ∀ᶠ n : ℕ in atTop, nc ≤ n ∧ ns ≤ n ∧ 6 * (C₂ + 1) * log n ^ 2 ≤ (n : ℝ) ^ aLF ∧
      2 * log n ^ 0 ≤ (n : ℝ) ^ (2 - aLF) :=
    (eventually_ge_atTop nc).and <| (eventually_ge_atTop ns).and <|
      (Tilt.ev_log_pow _ 2 aLF_pos).and (Tilt.ev_log_pow 2 0 (by unfold aLF; norm_num))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨V, hV1, n₀, fun n hn _ c ⟨i, hi⟩ => ?_⟩
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hn₀ n hn
  rw [pow_zero, mul_one] at hn4
  obtain ⟨hℓ9, hA4⟩ := hns n hn2
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set ℓ := log (n : ℝ)
  have hℓ1 : 1 ≤ ℓ := le_trans (by norm_num) hℓ9
  have hℓ0 : 0 < ℓ := by linarith
  set A := ⌈C₂ * ℓ ^ 2⌉₊
  have hAge : C₂ * ℓ ^ 2 ≤ A := Nat.le_ceil _
  have hAle : (A : ℝ) ≤ C₂ * ℓ ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hApos : (0 : ℝ) < A := lt_of_lt_of_le (by positivity) hAge
  set h := ⌊C₀ * n * ℓ / A⌋₊
  have hcomp' : ∀ c' : Config n, (∃ i, A ≤ size n i c') →
      (chain n c').real {ω | ∀ k ≤ h, ¬ consensus n (ω k)} ≤ ((n : ℝ) ^ 2)⁻¹ := by
    intro c' ⟨i', hi'⟩
    have hM : (A : ℝ) ≤ maxSize n c' := by exact_mod_cast hi'.trans (size_le_maxSize n c' i')
    have hM0 : (0 : ℝ) < maxSize n c' := hApos.trans_le hM
    refine le_trans (measureReal_mono ?_) (hnc n hn1 c' ?_)
    · intro ω hω k hk
      refine hω k (Nat.le_floor (hk.trans ?_))
      exact div_le_div_of_nonneg_left (by positivity) hApos hM
    · exact le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (hAge.trans hM)
  have hm₀ : V * ℓ ≤ maxSize n c := hi.trans (by exact_mod_cast size_le_maxSize n c i)
  have hm₀' : ℓ ≤ maxSize n c := le_trans (le_mul_of_one_le_left hℓ0.le hV1) hm₀
  obtain ⟨K, hK, R, hR, hP⟩ := largefinish_first_proved hℓ9 (hA4 A hAle) (by positivity) h hcomp' c hm₀'
  -- The time bound: `R + h ≤ ε n/ℓ`.
  have hRle : (R : ℝ) ≤ ε / 2 * (n / ℓ) := by
    refine hR.trans ?_
    have hs : √V * ℓ ≤ √(maxSize n c * ℓ) := by
      rw [show √V * ℓ = √(V * ℓ * ℓ) by
        rw [sqrt_mul' _ hℓ0.le, sqrt_mul (by linarith) ℓ, mul_assoc, mul_self_sqrt hℓ0.le]]
      exact sqrt_le_sqrt (mul_le_mul_of_nonneg_right hm₀ hℓ0.le)
    have hsV : 0 < √V := sqrt_pos.2 (by linarith)
    calc 16 * (n : ℝ) / ((1 / 10000) * √(maxSize n c * ℓ)) ≤ 16 * n / (α * (√V * ℓ)) := by
          gcongr
      _ = 16 / (α * √V) * (n / ℓ) := by field_simp
      _ ≤ ε / 2 * (n / ℓ) := mul_le_mul_of_nonneg_right hVε (by positivity)
  have hhle : (h : ℝ) ≤ ε / 2 * (n / ℓ) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    calc C₀ * n * ℓ / A ≤ C₀ * n * ℓ / (C₂ * ℓ ^ 2) := div_le_div_of_nonneg_left (by positivity)
          (by positivity) hAge
      _ = C₀ / C₂ * (n / ℓ) := by field_simp
      _ ≤ ε / 2 * (n / ℓ) := mul_le_mul_of_nonneg_right hC₂ε (by positivity)
  have hRh : R + h ≤ ⌊ε * n / ℓ⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    have : ε * n / ℓ = ε / 2 * (n / ℓ) + ε / 2 * (n / ℓ) := by ring
    linarith
  refine le_trans (measureReal_mono ?_) (hP.trans ?_)
  · intro ω hω k hk
    exact hω k (hk.trans hRh)
  -- The failure bound.
  have hK' : (K : ℝ) ≤ C₂ * ℓ ^ 2 + 1 := (by exact_mod_cast hK : (K : ℝ) ≤ A).trans hAle
  have e2 : -((1 / 10000 : ℝ) ^ 2 / 100) = -(2 * aLF) := by unfold aLF; ring
  rw [e2]
  have hX : 3 * (C₂ * ℓ ^ 2 + 1) ≤ (n : ℝ) ^ aLF / 2 := by
    have : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ1
    nlinarith
  have h1 := mul_rpow_neg_two hnR hX
  have h2 := inv_sq_le hnR hn4
  have hpow : 0 ≤ (n : ℝ) ^ (-(2 * aLF)) := (rpow_pos_of_pos hnR _).le
  calc K * (3 * (n : ℝ) ^ (-(2 * aLF))) + ((n : ℝ) ^ 2)⁻¹
      ≤ 3 * (C₂ * ℓ ^ 2 + 1) * (n : ℝ) ^ (-(2 * aLF)) + ((n : ℝ) ^ 2)⁻¹ := by nlinarith
    _ ≤ (n : ℝ) ^ (-aLF) / 2 + (n : ℝ) ^ (-aLF) / 2 := add_le_add h1 h2
    _ = (n : ℝ) ^ (-aLF) := by ring

end ReportFacts.Main

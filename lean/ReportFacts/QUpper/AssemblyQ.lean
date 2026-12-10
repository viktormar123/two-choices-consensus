import ReportFacts.QUpper.LargeCenterQ
import ReportFacts.QUpper.TrialsQ
import ReportFacts.QUpper.CentersQExist
import ReportFacts.MainAux4

/-!
# The uniform upper bound for the `q`-sample chain (Theorem 4.4, `thm:qupper`), from Lemmas `lem:largefinish` and `lem:tilt`

`upper_uniform_q_of` is the proof of the uniform upper bound of Theorem `thm:main` at power `q ≥ 3`, with
Lemma `lem:largefinish` (`LargeFinishQ`) and Lemma `lem:tilt` (`TiltQStmt`) at power `q` as hypotheses. Fix
`ε > 0`, `V` from `lem:largefinish` for `ε/4`, `U = 𝒞_q + ε/2`, `H = ⌊U·(n/log n)^{q-1}⌋` and
`(𝒞_q/U)^{1/(q-1)} < ρ < 1`.

* If the largest group has at least `V log n` holders, `lem:largefinish` finishes.
* Otherwise take the `q`-centers from the initial sizes (`centersQ_exist_mem`).
  - If every center stays below `3V log n` on `[0,H]`: many trials (`trials_at_q`, with `lem:tilt` and tracking
    `trackingQ_asymptotic`).
  - If some center reaches `3V log n` by `H`: `largecenter_asymptoticQ` at the integer time `H' ≤ H` of
    `firstQ_hit`.
  In both sub-branches some group reaches `J = ⌈2V log n⌉ ≥ V log n` by `H`, and `lem:largefinish` restarted at
  that hit (`largefinish_restart_q`) finishes within `⌊(ε/4)(n/log n)^{q-1}⌋` more rounds.
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.QSample

open ReportFacts.QUpper ReportFacts.CentersQ

/-- **Lemma `lem:largefinish` at power `q`, uniform form.** From any start with a group of at least `V log n`
holders, no consensus within `⌊ε(n/log n)^{q-1}⌋` rounds has probability at most `n^{-a}`. -/
def LargeFinishQ (q : ℕ) [NeZero q] (ε : ℝ) : Prop :=
  ∃ V : ℝ, 1 ≤ V ∧ ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c : Config n,
    (∃ i, V * log n ≤ size n i c) →
    (chain n q c).real {ω | ∀ k ≤ ⌊ε * ((n : ℝ) / log n) ^ (q - 1)⌋₊, ¬ TwoChoices.consensus n (ω k)}
      ≤ (n : ℝ) ^ (-a)

/-- **Lemma `lem:tilt` at power `q`** (growing excess), in the form used by the many-trials branch. -/
def TiltQStmt (q : ℕ) [NeZero q] : Prop :=
  ∀ K C₁ U ρ : ℝ, 1 ≤ K → 0 ≤ C₁ → ReportFacts.C q < U → (ReportFacts.C q / U) ^ (1 / ((q : ℝ) - 1)) < ρ →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n] (y : Fin n → ℝ → ℝ) (i₀ : Fin n) (J j₀ : ℕ),
      IsCentersQ (n : ℝ) q (⌊U * ((n : ℝ) / log n) ^ (q - 1)⌋₊ : ℝ) y → (∀ i, 0 ≤ y i 0) → ∑ i, y i 0 = n →
      (∀ t ∈ Icc (0 : ℝ) (⌊U * ((n : ℝ) / log n) ^ (q - 1)⌋₊ : ℝ), ∀ i, y i t ≤ K * log n) →
      (J : ℝ) ≤ K * log n → y i₀ 0 = j₀ → 1 ≤ j₀ → j₀ < J →
      (∀ t : ℕ, t ≤ ⌊U * ((n : ℝ) / log n) ^ (q - 1)⌋₊ →
        DbarQ (n : ℝ) q y t ≤ y i₀ t ^ (q - 1) + C₁ * log n ^ (q - 2)) →
      (n : ℝ) ^ (-ρ) ≤ 1 - avoidQ (n := n) (q := q) J ⌊U * ((n : ℝ) / log n) ^ (q - 1)⌋₊
        (fun t => DbarQ (n : ℝ) q y t + log n ^ ((q : ℝ) - 5 / 4)) ⌊U * ((n : ℝ) / log n) ^ (q - 1)⌋₊ j₀

/-- **Restart of `lem:largefinish` at the first hit of `J`.** -/
theorem largefinish_restart_q (n q : ℕ) [NeZero n] [NeZero q] (c₀ : Config n) {L : ℝ} {J : ℕ}
    (hLJ : L ≤ J) (H h : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ c : Config n, (∃ i, L ≤ size n i c) →
      (chain n q c).real {ω | ∀ k ≤ h, ¬ TwoChoices.consensus n (ω k)} ≤ δ) :
    (chain n q c₀).real {ω | ∀ k ≤ H + h, ¬ TwoChoices.consensus n (ω k)}
      ≤ (chain n q c₀).real {ω | ∀ k ≤ H, ∀ i, size n i (ω k) < J} + δ := by
  have h1 := GChain.restart_le (stepKernel n q) c₀ (Big := {c | ∃ i, J ≤ size n i c})
    (Good := {c | TwoChoices.consensus n c}) (S := {c | ∃ i, L ≤ size n i c})
    (fun c ⟨i, hi⟩ => ⟨i, hLJ.trans (by exact_mod_cast hi)⟩) H h hδ0 (fun c hc => hδ c hc)
  convert h1 using 3
  all_goals first
    | rfl
    | (ext ω; simp only [Set.mem_ofPred_eq, Set.mem_setOf_eq, not_exists, not_le])

set_option maxHeartbeats 8000000 in
/-- **The uniform upper bound for the `q`-sample chain, from `lem:largefinish` and `lem:tilt`.** For `q ≥ 3` and
`ε > 0` there are `c > 0` and `n₀` such that for `n ≥ n₀` and every start, the probability that no consensus
occurs at any time `k ≤ (𝒞_q + ε)·(n/log n)^{q-1}` is at most `n^{-c}`. -/
theorem upper_uniform_q_of (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hTilt : TiltQStmt q) {ε : ℝ} (hε : 0 < ε)
    (hLFq : LargeFinishQ q (ε / 4)) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ c₀ : Config n,
      (chain n q c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ (ReportFacts.C q + ε) * ((n : ℝ) / log n) ^ (q - 1) →
        ¬ TwoChoices.consensus n (ω k)} ≤ (n : ℝ) ^ (-c) := by
  have hq2 : 2 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  obtain ⟨V, hV1, aLF, haLF, nLF, hLF⟩ := hLFq
  have hCq := ReportFacts.C_pos hq2
  set U := ReportFacts.C q + ε / 2 with hUdef
  have hU : ReportFacts.C q < U := by linarith
  have hU0 : 0 < U := by linarith
  set U' := max U 1
  have hU'1 : 1 ≤ U' := le_max_right _ _
  have hUU' : U ≤ U' := le_max_left _ _
  have hθ : (ReportFacts.C q / U) ^ (1 / ((q : ℝ) - 1)) < 1 := by
    have hq' : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
    exact rpow_lt_one (by positivity) ((div_lt_one hU0).2 hU) (by
      have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      positivity)
  set ρ := ((ReportFacts.C q / U) ^ (1 / ((q : ℝ) - 1)) + 1) / 2 with hρdef
  have hρ : (ReportFacts.C q / U) ^ (1 / ((q : ℝ) - 1)) < ρ := by rw [hρdef]; linarith
  have hρ1 : ρ < 1 := by rw [hρdef]; linarith
  set K := 3 * V + 1
  have hK : 1 ≤ K := by linarith
  have hC₁ : 0 ≤ (3 * V) ^ (q - 1) * exp ((3 * V) ^ (q - 1) * U) := by positivity
  obtain ⟨nT, hT⟩ := hTilt K _ U ρ hK hC₁ hU hρ
  obtain ⟨nTr, hTr⟩ := trackingQ_asymptotic q hq2 K U' hK hU'1
  obtain ⟨κ, hκ, nLC, hLC⟩ := largecenter_asymptoticQ q hq2 V U' hV1 hU'1
  set c := min aLF (min κ 1) / 2 with hcdef
  have hmin : 0 < min aLF (min κ 1) := by positivity
  have hc : 0 < c := by rw [hcdef]; positivity
  have hca : c < aLF := by have := min_le_left aLF (min κ 1); rw [hcdef]; linarith
  have hcκ : c < κ := by
    have := min_le_left κ 1; have := min_le_right aLF (min κ 1); rw [hcdef]; linarith
  have hc1 : c < 1 := by
    have := min_le_right κ 1; have := min_le_right aLF (min κ 1); rw [hcdef]; linarith
  have ev : ∀ᶠ n : ℕ in atTop, nLF ≤ n ∧ nT ≤ n ∧ nTr ≤ n ∧ nLC ≤ n ∧ 1 ≤ log n ∧
      (3 * V + 1) * log n ^ 1 ≤ (n : ℝ) ^ (1 : ℝ) ∧
      (3 * V) ^ q * log n ^ q ≤ (n : ℝ) ^ (1 : ℝ) ∧
      V * log n ^ 3 ≤ (n : ℝ) ^ (1 - ρ) ∧
      1 * log n ^ 0 * (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-c) / 4 ∧
      16 * U' * (K + 2) ^ (q + 1) * log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-c) / 4 ∧
      16 * U' * (3 * V + 2) ^ (q + 1) * log n ^ 2 * (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-c) / 4 ∧
      2 * log n ^ 0 * (n : ℝ) ^ (-κ) ≤ (n : ℝ) ^ (-c) / 4 ∧
      1 * log n ^ 0 * (n : ℝ) ^ (-aLF) ≤ (n : ℝ) ^ (-c) / 4 :=
    (eventually_ge_atTop nLF).and <| (eventually_ge_atTop nT).and <| (eventually_ge_atTop nTr).and <|
      (eventually_ge_atTop nLC).and <| (Tilt.ev_le_log 1).and <|
      (Tilt.ev_log_pow _ 1 one_pos).and <| (Tilt.ev_log_pow _ q one_pos).and <|
      (Tilt.ev_log_pow _ 3 (by linarith)).and <|
      (Main.ev_small 1 0 hc1).and <| (Main.ev_small _ 2 hc1).and <| (Main.ev_small _ 2 hc1).and <|
      (Main.ev_small 2 0 hcκ).and (Main.ev_small 1 0 hca)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ev
  refine ⟨c, hc, n₀, fun n hn _ c₀ => ?_⟩
  obtain ⟨hnLF, hnT, hnTr, hnLC, hℓ, e1, e2, e4, s1, s2, s3, s4, s5⟩ := hn₀ n hn
  simp only [pow_one, rpow_one, pow_zero, mul_one, one_mul] at e1 e2 s1 s4 s5
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  set ℓ := log (n : ℝ)
  have hℓ0 : 0 < ℓ := by linarith
  have hpc : 0 < (n : ℝ) ^ (-c) := rpow_pos_of_pos hnR _
  have hinv : (n : ℝ) ^ (-(1 : ℝ)) = 1 / n := by rw [rpow_neg_one, one_div]
  rw [hinv] at s1 s2 s3
  set X := ((n : ℝ) / ℓ) ^ (q - 1)
  have hX0 : 0 ≤ X := by positivity
  set h := ⌊ε / 4 * X⌋₊
  have hhle : (h : ℝ) ≤ ε / 4 * X := Nat.floor_le (by positivity)
  have hnN : (n : ℝ) ≤ (n : ℝ) ^ (q - 1) := le_self_pow₀ hn1 (by omega)
  -- Case 1: a large group.
  by_cases hbig : ∃ i, V * ℓ ≤ size n i c₀
  · refine le_trans (measureReal_mono ?_) ((hLF n hnLF c₀ hbig).trans (by linarith))
    intro ω hω k hk
    refine hω k ((Nat.cast_le.2 hk).trans (hhle.trans ?_))
    nlinarith
  push Not at hbig
  -- Case 2: all groups below `V log n`.
  set H := ⌊U * X⌋₊
  have hHle : (H : ℝ) ≤ U * X := Nat.floor_le (by positivity)
  have hHle' : (H : ℝ) ≤ U' * X := hHle.trans (by gcongr)
  set J := ⌈2 * V * ℓ⌉₊
  have hJ1 : V * ℓ ≤ J := le_trans (by nlinarith) (Nat.le_ceil _)
  have hJ2 : (J : ℝ) ≤ 2 * V * ℓ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hrestart : ∀ H₀ : ℕ, H₀ ≤ H → ∀ B : ℝ,
      (chain n q c₀).real {ω | ∀ t ≤ H₀, ∀ i, size n i (ω t) < J} ≤ B →
      (chain n q c₀).real {ω | ∀ k : ℕ, (k : ℝ) ≤ (ReportFacts.C q + ε) * X → ¬ TwoChoices.consensus n (ω k)}
        ≤ B + (n : ℝ) ^ (-aLF) := by
    intro H₀ hH₀ B hB
    have hr := largefinish_restart_q n q c₀ hJ1 H₀ h (rpow_pos_of_pos hnR _).le
      (fun c hc => hLF n hnLF c hc)
    refine le_trans (measureReal_mono ?_) (hr.trans (add_le_add hB le_rfl))
    intro ω hω k hk
    refine hω k ?_
    have h1 : (k : ℝ) ≤ H₀ + h := by exact_mod_cast hk
    have h2 : (H₀ : ℝ) ≤ H := by exact_mod_cast hH₀
    have h3 : (H₀ : ℝ) + h ≤ (ReportFacts.C q + ε) * X := by
      have e : (ReportFacts.C q + ε) * X = U * X + ε / 4 * X + ε / 4 * X := by rw [hUdef]; ring
      have : 0 ≤ ε / 4 * X := by positivity
      linarith
    linarith
  -- Numerical facts.
  have hb3 : 2 * V * ℓ + 1 ≤ 3 * V * ℓ := by nlinarith
  have hpowb : (3 * V * ℓ) ^ q ≤ n := by rw [mul_pow]; exact e2
  -- The centers.
  obtain ⟨y, hy, hy0, hmem⟩ := centersQ_exist_mem (ι := Fin n) hq1 hnR (H := (H : ℝ)) (Nat.cast_nonneg _)
    (fun i => (size n i c₀ : ℝ)) (fun i => Nat.cast_nonneg _) (TwoChoices.sum_size n c₀)
  have hpos : ∀ i, 0 ≤ y i 0 := fun i => by rw [hy0]; exact Nat.cast_nonneg _
  have hmass0 : ∑ i, y i 0 = n := by simp_rw [hy0]; exact TwoChoices.sum_size n c₀
  by_cases hall : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, y i t ≤ 3 * V * ℓ
  · -- Many trials.
    have hTat := fun (i₀ : Fin n) (j₀ : ℕ) (h0 : y i₀ 0 = j₀) (h1 : 1 ≤ j₀) (h2 : j₀ < J) hD =>
      hT n hnT y i₀ J j₀ hy hpos hmass0
        (fun t ht i => (hall t ht i).trans (by nlinarith)) (by nlinarith) h0 h1 h2 hD
    have hTr' := hTr n hnTr c₀ y H hHle' hy hy0 (fun t ht i => (hall t ht i).trans (by nlinarith))
    have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hw1 : 1 ≤ ℓ ^ ((q : ℝ) - 5 / 4) := one_le_rpow hℓ (by linarith)
    have hwle : ℓ ^ ((q : ℝ) - 5 / 4) ≤ ℓ ^ (q - 1) := by
      rw [← rpow_natCast, Nat.cast_sub hq1]
      exact rpow_le_rpow_of_exponent_le hℓ (by push_cast; linarith)
    have hn1' : (3 * V * ℓ) ^ (q - 1) + ℓ ^ ((q : ℝ) - 5 / 4) ≤ (n : ℝ) ^ (q - 1) := by
      have hsum := pow_add_pow_le (by positivity : (0 : ℝ) ≤ 3 * V * ℓ) hℓ0.le (by omega : q - 1 ≠ 0)
      have hle : 3 * V * ℓ + ℓ ≤ n := by linarith
      have := pow_le_pow_left₀ (by positivity) hle (q - 1)
      linarith
    have hn2' : (2 * V * ℓ + 1) ^ q ≤ n :=
      (pow_le_pow_left₀ (by positivity) hb3 q).trans hpowb
    have hbr := trials_at_q hq2 hV1 c₀ hℓ hbig (H := H) (by simpa [X] using hHle) hJ1 hJ2 y hy hy0 hall hw1
      hTat (by exact hTr') hn1' hn2'
      (by rwa [rpow_sub hnR, rpow_one, div_eq_mul_inv, ← rpow_neg hnR.le] at e4)
    refine (hrestart H le_rfl _ hbr).trans ?_
    have : 16 * U' * (K + 2) ^ (q + 1) * ℓ ^ 2 / n = 16 * U' * (K + 2) ^ (q + 1) * ℓ ^ 2 * (1 / n) := by ring
    linarith
  · -- A large center.
    push Not at hall
    have hbn : (3 * V * ℓ) ^ q ≤ (n : ℝ) ^ (q - 1) := hpowb.trans hnN
    obtain ⟨H', hH'1, hH'H, hH'b, i₀, hi₀⟩ := firstQ_hit hq1 (Nat.pos_of_neZero n) y hy hpos hmass0
      (b := 3 * V * ℓ) (fun i => by rw [hy0]; nlinarith [hbig i]) hbn
      (by obtain ⟨t, ht, i, hi⟩ := hall; exact ⟨t, ht, i, hi.le⟩)
    have hH'n : (H' : ℝ) ≤ U' * X := hH'H.trans hHle'
    have hbr := hLC n hnLC c₀ y H' i₀ hH'1 hH'n (hy.mono_horizon hH'H) hy0 hH'b hi₀
    have hH'N : H' ≤ H := by exact_mod_cast hH'H
    refine (hrestart H' hH'N _ hbr).trans ?_
    have : 16 * U' * (3 * V + 2) ^ (q + 1) * ℓ ^ 2 / n
        = 16 * U' * (3 * V + 2) ^ (q + 1) * ℓ ^ 2 * (1 / n) := by ring
    linarith

end ReportFacts.QSample

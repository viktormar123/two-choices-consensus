import Mathlib

/-!
# Deterministic facts for norm persistence

Monograph, Appendix B, Lemma `ne:norm` (norm persistence): `exp(-‖N_t‖_q/2)` is a supermartingale for the
`q`-sample rule. This file has the deterministic parts of the proof.

* `holder_tangent`: with `L = ‖c‖_q`, `∑ c_i^{q-1}·c'_i ≤ L^{q-1}·‖c'‖_q`. So with the weights
  `w_i = c_i^{q-1}/L^{q-1}`, `‖c'‖_q ≥ ∑ w_i c'_i`, while `∑ w_i c_i = L`.
* `pair_drift_eq`, `pair_drift_nonneg`: the drift identity `∑_{i,j} a_i b_j (w_j - w_i) = ½∑_{i,j} (a_i b_j - a_j b_i)(w_j - w_i)`,
  which with `a = c`, `b_j = c_j^q = c_j z_j` and `w` increasing in `z` is nonnegative.
* `pair_second_le`: the raw second moment is at most twice the drift.
-/

open Real Finset

namespace ReportFacts.QUpper

/-- **Hölder tangent.** For `q ≥ 2` and `c, c' ≥ 0`,
`∑ c_i^{q-1}·c'_i ≤ (∑ c_i^q)^{(q-1)/q}·(∑ c'_i^q)^{1/q}`. -/
theorem holder_tangent {ι : Type*} (s : Finset ι) {q : ℕ} (hq : 2 ≤ q) (c c' : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hc' : ∀ i ∈ s, 0 ≤ c' i) :
    ∑ i ∈ s, c i ^ (q - 1) * c' i
      ≤ (∑ i ∈ s, c i ^ q) ^ (((q : ℝ) - 1) / q) * (∑ i ∈ s, c' i ^ q) ^ (1 / (q : ℝ)) := by
  set Q : ℝ := (q : ℝ) with hQ
  have hQ2 : (2 : ℝ) ≤ Q := by rw [hQ]; exact_mod_cast hq
  set p : ℝ := Q / (Q - 1) with hp
  have hQ1 : 0 < Q - 1 := by linarith
  have hpq : p.HolderConjugate Q := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · rw [hp, lt_div_iff₀ hQ1]; linarith
    · rw [hp, inv_div]; field_simp; ring
  have h := inner_le_Lp_mul_Lq_of_nonneg s hpq (f := fun i => c i ^ (q - 1)) (g := c')
    (fun i hi => pow_nonneg (hc i hi) _) hc'
  have hf : ∀ i ∈ s, (c i ^ (q - 1)) ^ p = c i ^ q := by
    intro i hi
    rw [← rpow_natCast, ← rpow_mul (hc i hi), ← rpow_natCast]
    congr 1
    rw [hp, Nat.cast_sub (by omega), ← hQ]
    push_cast
    field_simp
  have hg : ∀ i ∈ s, c' i ^ Q = c' i ^ q := fun i _ => by rw [hQ, rpow_natCast]
  rw [sum_congr rfl hf, sum_congr rfl hg] at h
  have h1p : 1 / p = (Q - 1) / Q := by rw [hp]; field_simp
  rwa [h1p] at h

/-- The symmetrized drift: `∑_{i,j} a_i b_j (w_j - w_i) = ½∑_{i,j} (a_i b_j - a_j b_i)(w_j - w_i)`. -/
lemma pair_drift_eq {ι : Type*} (s : Finset ι) (a b w : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, a i * b j * (w j - w i)
      = (1 / 2) * ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) * (w j - w i) := by
  have hswap : ∑ i ∈ s, ∑ j ∈ s, a j * b i * (w j - w i)
      = -∑ i ∈ s, ∑ j ∈ s, a i * b j * (w j - w i) := by
    rw [sum_comm, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by ring
  have e : ∀ i j, (a i * b j - a j * b i) * (w j - w i)
      = a i * b j * (w j - w i) - a j * b i * (w j - w i) := fun i j => by ring
  simp only [e, sum_sub_distrib, hswap]
  ring

/-- **The drift of the Hölder tangent is nonnegative.** With `b_j = a_j·z_j`, `a ≥ 0` and `w` varying
together with `z`, `∑_{i,j} a_i b_j (w_j - w_i) = ½∑ a_i a_j (z_j - z_i)(w_j - w_i) ≥ 0`. -/
theorem pair_drift_nonneg {ι : Type*} (s : Finset ι) (a z w : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hzw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (z j - z i) * (w j - w i)) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * (a j * z j) * (w j - w i) := by
  rw [pair_drift_eq]
  refine mul_nonneg (by norm_num) (sum_nonneg fun i hi => sum_nonneg fun j hj => ?_)
  have e : (a i * (a j * z j) - a j * (a i * z i)) * (w j - w i)
      = a i * a j * ((z j - z i) * (w j - w i)) := by ring
  rw [e]
  exact mul_nonneg (mul_nonneg (ha i hi) (ha j hj)) (hzw i hi j hj)

/-- **The raw second moment is at most twice the drift.** With `a ≥ 0`, `z ≤ K` and `w = z/K`:
`∑_{i,j} a_i (a_j z_j) (w_j - w_i)² ≤ 2·∑_{i,j} a_i (a_j z_j) (w_j - w_i)`. -/
theorem pair_second_le {ι : Type*} (s : Finset ι) (a z : ι → ℝ) {K : ℝ} (hK : 0 < K)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hzK : ∀ i ∈ s, z i ≤ K) :
    ∑ i ∈ s, ∑ j ∈ s, a i * (a j * z j) * (z j / K - z i / K) ^ 2
      ≤ 2 * ∑ i ∈ s, ∑ j ∈ s, a i * (a j * z j) * (z j / K - z i / K) := by
  have hswap : ∑ i ∈ s, ∑ j ∈ s, a j * (a i * z i) * (z j / K - z i / K) ^ 2
      = ∑ i ∈ s, ∑ j ∈ s, a i * (a j * z j) * (z j / K - z i / K) ^ 2 := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hsq : ∑ i ∈ s, ∑ j ∈ s, a i * (a j * z j) * (z j / K - z i / K) ^ 2
      = (1 / 2) * ∑ i ∈ s, ∑ j ∈ s, a i * a j * (z i + z j) * (z j / K - z i / K) ^ 2 := by
    have e : ∀ i j, a i * a j * (z i + z j) * (z j / K - z i / K) ^ 2
        = a i * (a j * z j) * (z j / K - z i / K) ^ 2
          + a j * (a i * z i) * (z j / K - z i / K) ^ 2 := fun i j => by ring
    simp only [e, sum_add_distrib, hswap]
    ring
  rw [hsq, pair_drift_eq]
  have hterm : ∀ i ∈ s, ∀ j ∈ s, a i * a j * (z i + z j) * (z j / K - z i / K) ^ 2
      ≤ 2 * ((a i * (a j * z j) - a j * (a i * z i)) * (z j / K - z i / K)) := by
    intro i hi j hj
    have e : (a i * (a j * z j) - a j * (a i * z i)) * (z j / K - z i / K)
        = a i * a j * K * (z j / K - z i / K) ^ 2 := by field_simp
    rw [e]
    have hA : 0 ≤ a i * a j * (z j / K - z i / K) ^ 2 :=
      mul_nonneg (mul_nonneg (ha i hi) (ha j hj)) (sq_nonneg _)
    nlinarith [hzK i hi, hzK j hj]
  have hsum := sum_le_sum fun i hi => sum_le_sum fun j hj => hterm i hi j hj
  simp only [← mul_sum] at hsum
  linarith

end ReportFacts.QUpper

import ReportFacts.GeneralQ

/-!
# Deterministic steps of the proof of Proposition `prop:qlower` (general `q`)

* `qlaplace_sum`, `qlaplace_prod`: for real `q ≥ 2`, `1 ≤ k < n` and `s > 0`,
  `∏_{r=k}^{n-1} (1 + s/r^q)⁻¹ ≤ exp[-q·I_q·s^{1/q} + k·log(1 + s/k^q) + q·k + s/n^{q-1}]`.
* `qlower_exponent`: with `σ = (I/c)^{1/(q-1)}·ℓ`, the exponent `σ^q·c/ℓ^{q-1} - q·I·σ` equals
  `-((q-1)^{q-1}·I^q/c)^{1/(q-1)}·ℓ`, that is `-(𝒞_q/c)^{1/(q-1)}·log n` when `I = I_q` and `ℓ = log n`.
-/

open Real MeasureTheory Set

namespace ReportFacts

/-- `g_q(x) = log(1 + s/x^q)`. -/
noncomputable def gq (q s x : ℝ) : ℝ := log (1 + s / x ^ q)

lemma gq_nonneg {q s : ℝ} (hs : 0 ≤ s) {x : ℝ} (hx : 0 < x) : 0 ≤ gq q s x :=
  log_nonneg (by have : 0 ≤ s / x ^ q := by positivity
                 linarith)

lemma gq_antitoneOn {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s) : AntitoneOn (gq q s) (Ioi 0) := by
  intro x hx y hy hxy
  have hx : (0 : ℝ) < x := hx
  have hy : (0 : ℝ) < y := hy
  unfold gq
  apply log_le_log (by positivity)
  gcongr

/-- `g_q(x) ≤ s/x^q`. -/
lemma gq_le {q s : ℝ} (hs : 0 ≤ s) {x : ℝ} (hx : 0 < x) : gq q s x ≤ s * x ^ (-q) := by
  have h : 0 < 1 + s / x ^ q := by positivity
  have := log_le_sub_one_of_pos h
  rw [gq, rpow_neg hx.le, ← div_eq_mul_inv]; linarith

/-- On `(0, k]`: `g_q(x) ≤ g_q(k) + q·(log k - log x)`. -/
lemma gq_le_near_zero {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s) {k x : ℝ} (hx : 0 < x) (hxk : x ≤ k) :
    gq q s x ≤ gq q s k + q * (log k - log x) := by
  have hk : 0 < k := lt_of_lt_of_le hx hxk
  have hxq : 0 < x ^ q := rpow_pos_of_pos hx q
  have hkq : 0 < k ^ q := rpow_pos_of_pos hk q
  have hlog : q * (log k - log x) = log (k ^ q / x ^ q) := by
    rw [log_div hkq.ne' hxq.ne', log_rpow hk, log_rpow hx]; ring
  rw [hlog, gq, gq, ← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  have hxkq : x ^ q ≤ k ^ q := rpow_le_rpow hx.le hxk hq.le
  rw [show (1 + s / k ^ q) * (k ^ q / x ^ q) = (k ^ q + s) / x ^ q by field_simp,
    show 1 + s / x ^ q = (x ^ q + s) / x ^ q by field_simp]
  gcongr

/-- **Proof of Proposition `prop:qlower`, sum form.** -/
theorem qlaplace_sum {q s : ℝ} (hq : 2 ≤ q) (hs : 0 < s) {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    q * (π / (q * sin (π / q))) * s ^ (1 / q) - k * log (1 + s / (k : ℝ) ^ q) - q * k
        - s / (n : ℝ) ^ (q - 1)
      ≤ ∑ r ∈ Finset.Ico k n, log (1 + s / (r : ℝ) ^ q) := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hkn)
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
  set G := q * (π / (q * sin (π / q))) * s ^ (1 / q) with hG
  have hGval : ∫ x in Ioi (0 : ℝ), gq q s x = G := integral_log_one_add_div_rpow hq1 hs
  have hGpos : 0 < G := by
    have hsin : 0 < sin (π / q) := sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hq1)
    positivity
  have hint : IntegrableOn (gq q s) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [hGval]; exact hGpos.ne')
  -- Split `(0,∞) = (0,k] ∪ (k,n] ∪ (n,∞)`.
  have hsplit : G = (∫ x in Ioc 0 (k : ℝ), gq q s x) + (∫ x in Ioc (k : ℝ) n, gq q s x)
      + ∫ x in Ioi (n : ℝ), gq q s x := by
    rw [← hGval, ← Ioc_union_Ioi_eq_Ioi hk0.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hk0.le)),
      ← Ioc_union_Ioi_eq_Ioi hkn',
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set fun x hx => lt_trans hk0 hx.1)
        (hint.mono_set (Ioi_subset_Ioi (hk0.le.trans hkn'))), add_assoc]
  -- The sum dominates the middle integral.
  have hmid : ∫ x in Ioc (k : ℝ) n, gq q s x ≤ ∑ r ∈ Finset.Ico k n, gq q s r := by
    rw [← intervalIntegral.integral_of_le hkn']
    refine AntitoneOn.integral_le_sum_Ico hkn.le ((gq_antitoneOn hq0 hs.le).mono fun x hx => ?_)
    exact lt_of_lt_of_le hk0 hx.1
  -- The integral near zero.
  have hzero : ∫ x in Ioc 0 (k : ℝ), gq q s x ≤ k * gq q s k + q * k := by
    have hlogint : IntegrableOn log (Ioc 0 (k : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hk0.le).mp intervalIntegral.intervalIntegrable_log'
    have hbound : IntegrableOn (fun x => gq q s k + q * (log k - log x)) (Ioc 0 (k : ℝ)) := by
      refine (integrableOn_const ?_).add ((integrableOn_const ?_).sub hlogint |>.const_mul q)
      · simp
      · simp
    calc ∫ x in Ioc 0 (k : ℝ), gq q s x
        ≤ ∫ x in Ioc 0 (k : ℝ), (gq q s k + q * (log k - log x)) :=
          setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) hbound measurableSet_Ioc
            fun x hx => gq_le_near_zero hq0 hs.le hx.1 hx.2
      _ = k * gq q s k + q * k := by
          have heq : ∫ x in Ioc 0 (k : ℝ), (gq q s k + q * (log k - log x))
              = ∫ x in Ioc 0 (k : ℝ), ((gq q s k + q * log k) - q * log x) := by
            congr 1; funext x; ring
          rw [heq, integral_sub (integrableOn_const (by simp)) (hlogint.const_mul q),
            integral_const_mul, setIntegral_const, ← intervalIntegral.integral_of_le hk0.le,
            integral_log]
          simp [Measure.real, Real.volume_Ioc]
          ring
  -- The tail.
  have htail : ∫ x in Ioi (n : ℝ), gq q s x ≤ s / (n : ℝ) ^ (q - 1) := by
    have hpow : IntegrableOn (fun x : ℝ => s * x ^ (-q)) (Ioi (n : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hn0).const_mul s
    calc ∫ x in Ioi (n : ℝ), gq q s x
        ≤ ∫ x in Ioi (n : ℝ), s * x ^ (-q) :=
          setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi hn0.le)) hpow measurableSet_Ioi
            fun x hx => gq_le hs.le (lt_trans hn0 hx)
      _ = s * ((n : ℝ) ^ (1 - q) / (q - 1)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hn0]
          congr 1
          rw [show -q + 1 = 1 - q by ring, neg_div, ← div_neg, neg_sub]
      _ ≤ s / (n : ℝ) ^ (q - 1) := by
          rw [show (1 : ℝ) - q = -(q - 1) by ring, rpow_neg hn0.le]
          have hnq : 0 < (n : ℝ) ^ (q - 1) := rpow_pos_of_pos hn0 _
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hnq]
          have : (1 : ℝ) ≤ q - 1 := by linarith
          have h1 : s * ((n : ℝ) ^ (q - 1))⁻¹ * (n : ℝ) ^ (q - 1) = s := by field_simp
          nlinarith [h1]
  simp only [gq] at hmid hzero htail hsplit
  linarith

/-- **Proof of Proposition `prop:qlower`, product form.** For real `q ≥ 2`, `1 ≤ k < n`, `s > 0`:
`∏_{r=k}^{n-1} (1 + s/r^q)⁻¹ ≤ exp[-q·I_q·s^{1/q} + k·log(1 + s/k^q) + q·k + s/n^{q-1}]`. -/
theorem qlaplace_prod {q s : ℝ} (hq : 2 ≤ q) (hs : 0 < s) {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ∏ r ∈ Finset.Ico k n, (1 + s / (r : ℝ) ^ q)⁻¹
      ≤ exp (-(q * (π / (q * sin (π / q))) * s ^ (1 / q)) + k * log (1 + s / (k : ℝ) ^ q)
          + q * k + s / (n : ℝ) ^ (q - 1)) := by
  have hpos : ∀ r ∈ Finset.Ico k n, 0 < (1 + s / (r : ℝ) ^ q)⁻¹ := fun r hr => by
    have : (0 : ℝ) < r := by exact_mod_cast lt_of_lt_of_le hk (Finset.mem_Ico.mp hr).1
    positivity
  rw [← exp_log (Finset.prod_pos hpos), log_prod (fun r hr => (hpos r hr).ne')]
  apply exp_le_exp.mpr
  have := qlaplace_sum hq hs hk hkn
  simp only [log_inv, Finset.sum_neg_distrib]
  linarith

/-- **Proof of Proposition `prop:qlower`, the optimum.** For `q > 1` and `I, c, ℓ > 0`, put
`σ = (I/c)^{1/(q-1)}·ℓ` (the report's `s^{1/q}`). Then
`σ^q·c/ℓ^{q-1} - q·I·σ = -((q-1)^{q-1}·I^q/c)^{1/(q-1)}·ℓ`. -/
theorem qlower_exponent {q I c ℓ : ℝ} (hq : 1 < q) (hI : 0 < I) (hc : 0 < c) (hℓ : 0 < ℓ) :
    ((I / c) ^ (q - 1)⁻¹ * ℓ) ^ q * c / ℓ ^ (q - 1) - q * I * ((I / c) ^ (q - 1)⁻¹ * ℓ)
      = -(((q - 1) ^ (q - 1) * I ^ q / c) ^ (q - 1)⁻¹ * ℓ) := by
  have hp : q - 1 ≠ 0 := by linarith
  have hp0 : 0 < q - 1 := by linarith
  set A := (I / c) ^ (q - 1)⁻¹ with hA
  have hA0 : 0 < A := rpow_pos_of_pos (by positivity) _
  have hAp : A ^ (q - 1) = I / c := rpow_inv_rpow (by positivity) hp
  have hAq : A ^ q = A ^ (q - 1) * A := by
    rw [← rpow_add_one hA0.ne']; ring_nf
  have hℓq : ℓ ^ q = ℓ ^ (q - 1) * ℓ := by
    rw [← rpow_add_one hℓ.ne']; ring_nf
  have hIq : I ^ q = I ^ (q - 1) * I := by
    rw [← rpow_add_one hI.ne']; ring_nf
  have hrhs : ((q - 1) ^ (q - 1) * I ^ q / c) ^ (q - 1)⁻¹ = (q - 1) * I * A := by
    rw [hIq, show (q - 1) ^ (q - 1) * (I ^ (q - 1) * I) / c = ((q - 1) * I) ^ (q - 1) * (I / c) by
      rw [mul_rpow hp0.le hI.le]; ring]
    rw [mul_rpow (by positivity) (by positivity), rpow_rpow_inv (by positivity) hp]
  rw [hrhs, mul_rpow hA0.le hℓ.le, hAq, hAp, hℓq]
  have hℓp : 0 < ℓ ^ (q - 1) := rpow_pos_of_pos hℓ _
  field_simp
  ring

end ReportFacts

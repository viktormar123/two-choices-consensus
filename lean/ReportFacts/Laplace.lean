import ReportFacts.LogIntegral

/-!
# The finite sum bound of Lemma `lem:laplace`

For `1 ≤ k < L` and `s > 0`,
`∑_{j=k}^{L-1} log(1 + s/j²) ≥ π√s - k·log(1 + s/k²) - 2k - s/L`.
Exponentiated, this is the bound `∏_{j=k}^{L-1} (1 + s/j²)⁻¹ ≤ exp[-π√s + k·log(1+s/k²) + 2k + s/L]`
that the report's proof of Lemma `lem:laplace` gives for `𝔼[e^{-s S_{k,L}}]`.
The identity `𝔼[e^{-s S_{k,L}}] = ∏_{j=k}^{L-1} (1 + s/j²)⁻¹` (independent exponentials) is
probabilistic and is not formalized here.
-/

open Real Filter Topology MeasureTheory Set

namespace ReportFacts

lemma g_antitoneOn (s : ℝ) (hs : 0 ≤ s) : AntitoneOn (g s) (Ioi 0) := by
  intro x hx y hy hxy
  have hx : 0 < x := hx
  unfold g
  apply log_le_log (by positivity)
  gcongr

/-- The sum dominates the integral from `k` to `L` (sum–integral comparison for decreasing `g`). -/
lemma integral_le_sum (s : ℝ) (hs : 0 ≤ s) (k L : ℕ) (hk : 1 ≤ k) (hkL : k ≤ L) :
    ∫ x in (k : ℝ)..L, g s x ≤ ∑ j ∈ Finset.Ico k L, g s j := by
  refine AntitoneOn.integral_le_sum_Ico hkL ((g_antitoneOn s hs).mono fun x hx => ?_)
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact lt_of_lt_of_le (by linarith : (0 : ℝ) < k) hx.1

/-- The missing integral at zero: `F(k) ≤ k·g(k) + 2k`, from `arctan y ≤ y`. -/
lemma F_le (s : ℝ) (hs : 0 < s) {x : ℝ} (hx : 0 < x) : F s x ≤ x * g s x + 2 * x := by
  have hr : 0 < √s := sqrt_pos.mpr hs
  rw [F_eq s hx hs]
  have ha : arctan (x / √s) ≤ x / √s := arctan_le_self (by positivity)
  have : 2 * √s * arctan (x / √s) ≤ 2 * √s * (x / √s) := by gcongr
  rw [show 2 * √s * (x / √s) = 2 * x by field_simp] at this
  linarith

/-- The missing integral at infinity: `F(L) ≥ π√s - s/L`. The function `F(x) + s/x` decreases on
`[L, ∞)` because `g(x) ≤ s/x²`, and it tends to `π√s`. -/
lemma F_ge (s : ℝ) (hs : 0 < s) {L : ℝ} (hL : 0 < L) : π * √s - s / L ≤ F s L := by
  set G : ℝ → ℝ := fun x => F s x + s / x
  have hderiv : ∀ x, 0 < x → HasDerivAt G (g s x - s / x ^ 2) x := by
    intro x hx
    have := (hasDerivAt_F s hx hs).add ((hasDerivAt_inv hx.ne').const_mul s)
    convert this using 1
    · ext y; simp [G, div_eq_mul_inv]
    · ring
  have hanti : AntitoneOn G (Ici L) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici L) ?_ ?_ ?_
    · exact fun x hx => (hderiv x (lt_of_lt_of_le hL hx)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun x hx => (hderiv x (lt_trans hL hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      have hx0 : 0 < x := lt_trans hL hx
      rw [(hderiv x hx0).deriv]
      linarith [g_le s hx0 hs.le]
  have hlim : Tendsto G atTop (𝓝 (π * √s + 0)) :=
    (tendsto_F s hs).add (tendsto_const_nhds.div_atTop tendsto_id)
  have hle : π * √s + 0 ≤ G L := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop L] with x hx
    exact hanti self_mem_Ici hx hx
  simp only [G] at hle
  linarith

/-- **Lemma `lem:laplace`, deterministic part (sum form).** -/
theorem laplace_sum (s : ℝ) (hs : 0 < s) (k L : ℕ) (hk : 1 ≤ k) (hkL : k < L) :
    π * √s - k * log (1 + s / (k : ℝ) ^ 2) - 2 * k - s / L
      ≤ ∑ j ∈ Finset.Ico k L, log (1 + s / (j : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hkL)
  have hkL' : (k : ℝ) ≤ L := by exact_mod_cast hkL.le
  have hFTC : ∫ x in (k : ℝ)..L, g s x = F s L - F s k := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      rw [uIcc_of_le hkL'] at hx
      exact hasDerivAt_F s (lt_of_lt_of_le hk0 hx.1) hs
    · refine AntitoneOn.intervalIntegrable ((g_antitoneOn s hs.le).mono fun x hx => ?_)
      rw [uIcc_of_le hkL'] at hx
      exact lt_of_lt_of_le hk0 hx.1
  have h1 := integral_le_sum s hs.le k L hk hkL.le
  have h2 := F_le s hs hk0
  have h3 := F_ge s hs hL0
  rw [hFTC] at h1
  simp only [g] at h1 h2 h3 ⊢
  linarith

/-- **Lemma `lem:laplace`, deterministic part (product form).** For `1 ≤ k < L` and `s > 0`,
`∏_{j=k}^{L-1} (1 + s/j²)⁻¹ ≤ exp[-π√s + k·log(1 + s/k²) + 2k + s/L]`. -/
theorem laplace_prod (s : ℝ) (hs : 0 < s) (k L : ℕ) (hk : 1 ≤ k) (hkL : k < L) :
    ∏ j ∈ Finset.Ico k L, (1 + s / (j : ℝ) ^ 2)⁻¹
      ≤ exp (-(π * √s) + k * log (1 + s / (k : ℝ) ^ 2) + 2 * k + s / L) := by
  have hpos : ∀ j ∈ Finset.Ico k L, 0 < (1 + s / (j : ℝ) ^ 2)⁻¹ := fun j _ => by positivity
  rw [← exp_log (Finset.prod_pos hpos), log_prod (fun j hj => (hpos j hj).ne')]
  apply exp_le_exp.mpr
  have := laplace_sum s hs k L hk hkL
  simp only [log_inv, Finset.sum_neg_distrib]
  linarith

end ReportFacts

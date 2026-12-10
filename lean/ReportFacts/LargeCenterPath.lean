import Mathlib

/-!
# The pathwise step in the proof of Lemma `lem:largecenter`

Let `X_r` be the chosen count and `y_r` its center at integer times. Then
* `X_{r+1} = X_r + X_r(X_r - D_r)/n + (Z_{r+1} - Z_r)`, where `Z` is the noise (`gmean` gives this drift);
* `|y_{r+1} - y_r - y_r(y_r - D̄_r)/n| ≤ ε` (`centers_step`);
* `|D_r - D̄_r| ≤ w` (tracking), `|X_r + y_r - D_r| ≤ 2b`, `|y_r| ≤ b`, `X_0 = y_0`, and `|Z_r| ≤ ζ` for `r ≤ R`.

With the identity `X(X-D) - y(y-D̄) = (X+y-D)(X-y) - y(D-D̄)` (`drift_identity_center`) the error satisfies
`|X_r - y_r| ≤ ζ + R(bw/n + ε) + (2b/n)∑_{v<r}|X_v - y_v|`, and the discrete Gronwall inequality
(`discrete_gronwall`) gives `|X_r - y_r| ≤ (ζ + R(bw/n + ε))·(1 + 2b/n)^r ≤ (ζ + R(bw/n + ε))·e^{2bR/n}`.
-/

open Real Finset

namespace ReportFacts

theorem drift_identity_center (X y D Dbar : ℝ) :
    X * (X - D) - y * (y - Dbar) = (X + y - D) * (X - y) - y * (D - Dbar) := by ring

/-- **Discrete Gronwall.** If `a_r ≤ A + L∑_{v<r} a_v` for `r ≤ R`, with `L ≥ 0`, then
`a_r ≤ A(1+L)^r` for `r ≤ R`. -/
theorem discrete_gronwall {a : ℕ → ℝ} {A L : ℝ} (hL : 0 ≤ L) {R : ℕ}
    (h : ∀ r ≤ R, a r ≤ A + L * ∑ v ∈ range r, a v) : ∀ r ≤ R, a r ≤ A * (1 + L) ^ r := by
  intro r hr
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    calc a r ≤ A + L * ∑ v ∈ range r, a v := h r hr
      _ ≤ A + L * ∑ v ∈ range r, A * (1 + L) ^ v := by
          gcongr with v hv
          exact ih v (mem_range.1 hv) (by have := mem_range.1 hv; omega)
      _ = A * (1 + L) ^ r := by
          rcases eq_or_lt_of_le hL with hL0 | hLpos
          · subst hL0; simp
          · rw [← mul_sum, geom_sum_eq (by linarith : 1 + L ≠ 1)]
            have hL0 : L ≠ 0 := hLpos.ne'
            rw [show (1 + L) - 1 = L by ring, mul_div_assoc', mul_comm L, div_mul_cancel₀ _ hL0]
            ring

/-- **The pathwise error bound of Lemma `lem:largecenter`.** -/
theorem largecenter_pathwise {X y D Dbar Z : ℕ → ℝ} {n b w ε ζ : ℝ} (hn : 0 < n) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hε : 0 ≤ ε) {R : ℕ}
    (hX : ∀ r < R, X (r + 1) = X r + X r * (X r - D r) / n + (Z (r + 1) - Z r))
    (hy : ∀ r < R, |y (r + 1) - y r - y r * (y r - Dbar r) / n| ≤ ε)
    (hD : ∀ r < R, |D r - Dbar r| ≤ w) (hsum : ∀ r < R, |X r + y r - D r| ≤ 2 * b)
    (hyb : ∀ r < R, |y r| ≤ b) (h0 : X 0 = y 0) (hZ0 : Z 0 = 0) (hZ : ∀ r ≤ R, |Z r| ≤ ζ) :
    ∀ r ≤ R, |X r - y r| ≤ (ζ + R * (b * w / n + ε)) * (1 + 2 * b / n) ^ r := by
  set e : ℕ → ℝ := fun r => X r - y r
  -- One step: `e_{r+1} - e_r - (Z_{r+1} - Z_r) = [(X+y-D) e_r - y(D - D̄)]/n - δ_r`.
  have hstep : ∀ r < R, |e (r + 1) - e r - (Z (r + 1) - Z r)| ≤ 2 * b / n * |e r| + (b * w / n + ε) := by
    intro r hr
    set δ := y (r + 1) - y r - y r * (y r - Dbar r) / n
    have hrepr : e (r + 1) - e r - (Z (r + 1) - Z r)
        = ((X r + y r - D r) * e r - y r * (D r - Dbar r)) / n - δ := by
      simp only [e, δ, hX r hr]
      rw [← drift_identity_center]
      field_simp
      ring
    rw [hrepr]
    have h1 : |(X r + y r - D r) * e r| ≤ 2 * b * |e r| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hsum r hr) (abs_nonneg _)
    have h2 : |y r * (D r - Dbar r)| ≤ b * w := by
      rw [abs_mul]; exact mul_le_mul (hyb r hr) (hD r hr) (abs_nonneg _) hb
    calc |((X r + y r - D r) * e r - y r * (D r - Dbar r)) / n - δ|
        ≤ |((X r + y r - D r) * e r - y r * (D r - Dbar r)) / n| + |δ| := abs_sub _ _
      _ ≤ (2 * b * |e r| + b * w) / n + ε := by
          gcongr
          · rw [abs_div, abs_of_pos hn]
            gcongr
            exact (abs_sub _ _).trans (add_le_add h1 h2)
          · exact hy r hr
      _ = 2 * b / n * |e r| + (b * w / n + ε) := by ring
  -- Summed: `|e_r| ≤ ζ + R(bw/n + ε) + (2b/n)∑_{v<r}|e_v|`.
  have hsumbd : ∀ r ≤ R, |e r| ≤ (ζ + R * (b * w / n + ε)) + 2 * b / n * ∑ v ∈ range r, |e v| := by
    intro r hr
    have htel : e r = Z r + ∑ v ∈ range r, (e (v + 1) - e v - (Z (v + 1) - Z v)) := by
      rw [sum_sub_distrib, sum_range_sub, sum_range_sub (fun v => Z v)]
      simp only [e, h0, hZ0]; ring
    have hc : (0 : ℝ) ≤ b * w / n + ε := by positivity
    calc |e r| ≤ |Z r| + ∑ v ∈ range r, |e (v + 1) - e v - (Z (v + 1) - Z v)| := by
          rw [htel]; exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
      _ ≤ ζ + ∑ v ∈ range r, (2 * b / n * |e v| + (b * w / n + ε)) := by
          gcongr with v hv
          · exact hZ r hr
          exact hstep v (by have := mem_range.1 hv; omega)
      _ = ζ + r * (b * w / n + ε) + 2 * b / n * ∑ v ∈ range r, |e v| := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]; ring
      _ ≤ (ζ + R * (b * w / n + ε)) + 2 * b / n * ∑ v ∈ range r, |e v| := by
          gcongr
  exact discrete_gronwall (a := fun r => |e r|) (by positivity) hsumbd

end ReportFacts

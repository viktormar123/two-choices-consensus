import ReportFacts.EnergyStep

/-!
# The drift of the energy (proof of Lemma `lem:energy`, Appendix)

Write `|v| = (∑_i v_i²)^{1/2}` (the report uses `‖v‖ = n^{-1/2}·|v|`), `D_x = n⁻¹∑_i x_i²` and
`f_i(x) = x_i·(x_i - D_x)`. For `x, y` of mass `n` with coordinates in `[0,B]`:

* `|D_x - D_y| ≤ 2·(B/n)^{1/2}·|x - y|`, here as `n·|D_x - D_y| ≤ 2·(Bn)^{1/2}·|x-y|` (`dbar_lip`);
* `|f(x) - f(y)| ≤ 4B·|x - y|` (`f_lip`; the report has `5B`).

With `m = x + f(x)/n` (the new means) and `r = z - y - f(y)/n` (the one-round error of the centers),
`|m - z| ≤ (1 + 4B/n)·|x - y| + |r|`. With `𝔼∑_k(N_k' - z_k)² ≤ |m - z|² + 2D` this gives the drift
(`energy_drift`):

`1 + 𝔼[Ψ̃_{t+1} ∣ 𝓕_t] ≤ (1 + 14B/n)·(1 + Ψ_t)`

when `4B/n ≤ 1` and `|r|² ≤ n·(B/n)²`. This is the report's `C_3 = 14`.
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts

section Vectors

variable {ι : Type*} [Fintype ι]

/-- The Euclidean length `|v|`. -/
noncomputable def l2 (v : ι → ℝ) : ℝ := √(∑ i, v i ^ 2)

lemma l2_nonneg (v : ι → ℝ) : 0 ≤ l2 v := sqrt_nonneg _

lemma l2_sq (v : ι → ℝ) : l2 v ^ 2 = ∑ i, v i ^ 2 :=
  sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Cauchy–Schwarz: `|∑ a_i b_i| ≤ |a|·|b|`. -/
lemma abs_sum_mul_le (a b : ι → ℝ) : |∑ i, a i * b i| ≤ l2 a * l2 b := by
  rw [← sqrt_sq_eq_abs, l2, l2, ← sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ a b)

/-- Minkowski: `|a + b| ≤ |a| + |b|`. -/
lemma l2_add (a b : ι → ℝ) : l2 (a + b) ≤ l2 a + l2 b := by
  have h : l2 (a + b) ^ 2 ≤ (l2 a + l2 b) ^ 2 := by
    rw [l2_sq, add_sq, l2_sq, l2_sq]
    have hcs := (le_abs_self _).trans (abs_sum_mul_le a b)
    calc ∑ i, (a + b) i ^ 2 = ∑ i, a i ^ 2 + 2 * ∑ i, a i * b i + ∑ i, b i ^ 2 := by
          simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := by nlinarith
  nlinarith [l2_nonneg (a + b), l2_nonneg a, l2_nonneg b]

lemma l2_neg (a : ι → ℝ) : l2 (-a) = l2 a := by simp [l2]

lemma l2_smul (c : ℝ) (a : ι → ℝ) : l2 (c • a) = |c| * l2 a := by
  rw [l2, l2, ← sqrt_sq_eq_abs, ← sqrt_mul (sq_nonneg _), Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, mul_pow]

/-- `|w ⊙ v| ≤ W·|v|` if `|w_i| ≤ W`. -/
lemma l2_mul_le {w v : ι → ℝ} {W : ℝ} (hW : ∀ i, |w i| ≤ W) : l2 (fun i => w i * v i) ≤ W * l2 v := by
  have hW0 : ∀ i, 0 ≤ W := fun i => (abs_nonneg _).trans (hW i)
  rw [l2, l2]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · simp
  rw [show W * √(∑ i, v i ^ 2) = √(W ^ 2 * ∑ i, v i ^ 2) by
    rw [sqrt_mul (sq_nonneg _), sqrt_sq (hW0 i0)]]
  refine sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq' (abs_le.1 (hW i)).1 (abs_le.1 (hW i)).2)) (sq_nonneg _)

variable (N : ℝ)

/-- `D_x = N⁻¹∑_i x_i²`. -/
noncomputable def dx (x : ι → ℝ) : ℝ := (∑ i, x i ^ 2) / N

/-- `f_i(x) = x_i·(x_i - D_x)`. -/
noncomputable def fx (x : ι → ℝ) (i : ι) : ℝ := x i * (x i - dx N x)

variable {N}

/-- Mass `N` and coordinates in `[0,B]`. -/
structure Box (B : ℝ) (x : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  le : ∀ i, x i ≤ B
  mass : ∑ i, x i = N

lemma Box.sq_sum_le {B : ℝ} {x : ι → ℝ} (hx : Box (N := N) B x) : ∑ i, x i ^ 2 ≤ B * N := by
  calc ∑ i, x i ^ 2 ≤ ∑ i, B * x i := Finset.sum_le_sum fun i _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hx.le i) (hx.nonneg i)
    _ = B * N := by rw [← Finset.mul_sum, hx.mass]

lemma Box.dx_mem {B : ℝ} {x : ι → ℝ} (hN : 0 < N) (hx : Box (N := N) B x) :
    0 ≤ dx N x ∧ dx N x ≤ B := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN.le, ?_⟩
  rw [dx, div_le_iff₀ hN]; exact hx.sq_sum_le

lemma Box.l2_le {B : ℝ} {x : ι → ℝ} (hx : Box (N := N) B x) : l2 x ≤ √(B * N) := by
  rw [l2]; exact sqrt_le_sqrt hx.sq_sum_le

/-- `N·|D_x - D_y| ≤ 2·(BN)^{1/2}·|x - y|`. -/
lemma dbar_lip {B : ℝ} {x y : ι → ℝ} (hN : 0 < N) (hx : Box (N := N) B x) (hy : Box (N := N) B y) :
    N * |dx N x - dx N y| ≤ 2 * √(B * N) * l2 (x - y) := by
  have hrw : N * (dx N x - dx N y) = ∑ i, (x - y) i * (x + y) i := by
    rw [dx, dx, ← sub_div, mul_div_cancel₀ _ hN.ne', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hxy : l2 (x + y) ≤ 2 * √(B * N) :=
    (l2_add x y).trans (by linarith [hx.l2_le, hy.l2_le])
  rw [show N * |dx N x - dx N y| = |N * (dx N x - dx N y)| by rw [abs_mul, abs_of_pos hN], hrw]
  refine (abs_sum_mul_le _ _).trans ?_
  rw [mul_comm (2 * √(B * N))]
  exact mul_le_mul_of_nonneg_left hxy (l2_nonneg _)

/-- `|f(x) - f(y)| ≤ 4B·|x - y|`. -/
lemma f_lip {B : ℝ} {x y : ι → ℝ} (hN : 0 < N) (hx : Box (N := N) B x) (hy : Box (N := N) B y) :
    l2 (fun i => fx N x i - fx N y i) ≤ 4 * B * l2 (x - y) := by
  obtain ⟨hDx0, hDxB⟩ := hx.dx_mem hN
  have hsplit : (fun i => fx N x i - fx N y i)
      = (fun i => (x i + y i - dx N x) * (x - y) i) + (-(dx N x - dx N y)) • y := by
    funext i; simp only [fx, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsplit]
  refine (l2_add _ _).trans ?_
  have h1 : l2 (fun i => (x i + y i - dx N x) * (x - y) i) ≤ 2 * B * l2 (x - y) :=
    l2_mul_le fun i => by
      rw [abs_le]; constructor <;> linarith [hx.nonneg i, hy.nonneg i, hx.le i, hy.le i]
  have h2 : l2 ((-(dx N x - dx N y)) • y) ≤ 2 * B * l2 (x - y) := by
    rw [l2_smul, abs_neg]
    have hd := dbar_lip hN hx hy
    have hyl := hy.l2_le
    -- `|D_x - D_y|·|y| ≤ (2√(BN)|x-y|/N)·√(BN) = 2B|x-y|`.
    have hsq : √(B * N) * √(B * N) = B * N :=
      mul_self_sqrt ((Finset.sum_nonneg fun i _ => sq_nonneg (x i)).trans hx.sq_sum_le)
    have : |dx N x - dx N y| * l2 y ≤ |dx N x - dx N y| * √(B * N) :=
      mul_le_mul_of_nonneg_left hyl (abs_nonneg _)
    refine this.trans ?_
    have h3 : |dx N x - dx N y| ≤ 2 * √(B * N) * l2 (x - y) / N := by
      rw [le_div_iff₀ hN, mul_comm]; exact hd
    calc |dx N x - dx N y| * √(B * N) ≤ 2 * √(B * N) * l2 (x - y) / N * √(B * N) :=
          mul_le_mul_of_nonneg_right h3 (sqrt_nonneg _)
      _ = 2 * B * l2 (x - y) := by
          field_simp
          rw [sq, hsq]
  linarith

end Vectors

namespace TwoChoices

variable (n : ℕ) [NeZero n]

omit [NeZero n] in
lemma sum_size (c : Config n) : ∑ k, (size n k c : ℝ) = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [show (n : ℝ) = ((∑ k, (Finset.univ.filter fun v => c v = k).card : ℕ) : ℝ) by exact_mod_cast h]
  push_cast; rfl

/-- The deterministic drift inequality behind `energy_drift`. -/
lemma drift_algebra {u δ ρ N : ℝ} (hN : 0 < N) (hu : 0 < u) (hu4 : 4 * u ≤ 1) (hδ : 0 ≤ δ)
    (hρ : 0 ≤ ρ) (hρ2 : ρ ^ 2 ≤ u ^ 2 * N) :
    ((1 + 4 * u) * δ + ρ) ^ 2 + 2 * (u * N) ≤ δ ^ 2 + 14 * u * (N + δ ^ 2) := by
  have h1 : (1 + 4 * u) ^ 2 ≤ 1 + 12 * u := by nlinarith
  have h2 : u * (4 * δ * ρ) ≤ u * (2 * u * δ ^ 2 + 2 * u * N) := by nlinarith [sq_nonneg (u * δ - ρ)]
  have h3 : 4 * δ * ρ ≤ 2 * u * δ ^ 2 + 2 * u * N := le_of_mul_le_mul_left h2 hu
  have h4 : 2 * (1 + 4 * u) * δ * ρ ≤ 4 * δ * ρ := by nlinarith [mul_nonneg hδ hρ]
  have h5 : ρ ^ 2 ≤ u * N := hρ2.trans (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)]

/-- **The drift of the energy.** Let `c` have all counts at most `B`, let `y` (the centers now) have mass `n`
and coordinates in `[0,B]`, and let `z` (the centers one round later) have coordinates at most `B`. If
`4B/n ≤ 1` and the one-round error `r = z - y - f(y)/n` of the centers has `|r|² ≤ B²/n`, then
`1 + 𝔼[Ψ̃'] ≤ (1 + 14B/n)·(1 + Ψ)`, where `Ψ̃'` is the clipped energy of the next configuration against `z`
and `Ψ` the energy of `c` against `y`. -/
theorem energy_drift (c : Config n) {B : ℝ} (hB : 0 < B) {y z : Fin n → ℝ}
    (hx : ∀ k, (size n k c : ℝ) ≤ B) (hy : Box (N := (n : ℝ)) B y)
    (hzB : ∀ k, z k ≤ B) (hr : l2 (fun k => z k - y k - fx n y k / n) ^ 2 ≤ B ^ 2 / n)
    (ha : 4 * B / n ≤ 1) :
    1 + ∫ σ, clipE n B z (update n c σ) ∂(sampleLaw n) ≤ (1 + 14 * B / n) * (1 + energy n y c) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set x : Fin n → ℝ := fun k => (size n k c : ℝ)
  have hxb : Box (N := (n : ℝ)) B x := ⟨fun k => Nat.cast_nonneg _, hx, sum_size n c⟩
  have hD : collision n c = dx n x := rfl
  have hm : ∀ k, ∑ v, lp n c v k = x k + fx n x k / n := by
    intro k
    rw [lp_sum_agents, hD]
    simp only [fx, x]
    field_simp
    ring
  set r : Fin n → ℝ := fun k => z k - y k - fx n y k / n
  -- `m - z = (x - y) + n⁻¹(f(x) - f(y)) - r`.
  have hdecomp : (fun k => ∑ v, lp n c v k - z k)
      = (x - y) + ((n : ℝ)⁻¹ • fun k => fx n x k - fx n y k) + -r := by
    funext k
    simp only [hm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, r]
    ring
  have hl2 : l2 (fun k => ∑ v, lp n c v k - z k) ≤ (1 + 4 * (B / n)) * l2 (x - y) + l2 r := by
    rw [hdecomp]
    refine (l2_add _ _).trans ?_
    rw [l2_neg]
    have := (l2_add (x - y) ((n : ℝ)⁻¹ • fun k => fx n x k - fx n y k))
    rw [l2_smul, abs_of_pos (inv_pos.2 hn)] at this
    have hf := f_lip hn hxb hy
    have : (n : ℝ)⁻¹ * l2 (fun k => fx n x k - fx n y k) ≤ 4 * (B / n) * l2 (x - y) := by
      calc (n : ℝ)⁻¹ * l2 (fun k => fx n x k - fx n y k) ≤ (n : ℝ)⁻¹ * (4 * B * l2 (x - y)) :=
            mul_le_mul_of_nonneg_left hf (inv_nonneg.2 hn.le)
        _ = 4 * (B / n) * l2 (x - y) := by ring
    linarith
  -- The expectation of the unclipped energy.
  have hE : ∫ σ, energy n z (update n c σ) ∂(sampleLaw n)
      ≤ (l2 (fun k => ∑ v, lp n c v k - z k) ^ 2 + 2 * B) / n := by
    unfold energy
    rw [integral_div]
    refine div_le_div_of_nonneg_right ((integral_sq_dist_le n c z).trans ?_) hn.le
    rw [l2_sq]
    have := (hxb.dx_mem hn).2
    rw [← hD] at this
    linarith
  have hclip : ∫ σ, clipE n B z (update n c σ) ∂(sampleLaw n)
      ≤ ∫ σ, energy n z (update n c σ) ∂(sampleLaw n) :=
    integral_mono Integrable.of_finite Integrable.of_finite fun σ => clipE_le_energy n hzB _
  have hΨ : energy n y c = l2 (x - y) ^ 2 / n := by
    rw [energy, l2_sq]; rfl
  rw [hΨ]
  -- The algebra.
  set u := B / n
  have hu : 0 < u := div_pos hB hn
  have hu4 : 4 * u ≤ 1 := by simpa [u, mul_div_assoc] using ha
  have hρ2 : l2 r ^ 2 ≤ u ^ 2 * n := by
    have : B ^ 2 / n = u ^ 2 * n := by simp only [u]; field_simp
    rw [← this]; exact hr
  have halg := drift_algebra hn hu hu4 (l2_nonneg (x - y)) (l2_nonneg r) hρ2
  have hsq : l2 (fun k => ∑ v, lp n c v k - z k) ^ 2 ≤ ((1 + 4 * u) * l2 (x - y) + l2 r) ^ 2 :=
    pow_le_pow_left₀ (l2_nonneg _) hl2 2
  have hBu : B = u * n := by simp only [u]; field_simp
  have key : (l2 (fun k => ∑ v, lp n c v k - z k) ^ 2 + 2 * B) / n
      ≤ 14 * B / n + (1 + 14 * B / n) * (l2 (x - y) ^ 2 / n) := by
    rw [div_le_iff₀ hn]
    have e : (14 * B / n + (1 + 14 * B / n) * (l2 (x - y) ^ 2 / n)) * n
        = 14 * u * n + l2 (x - y) ^ 2 + 14 * u * (l2 (x - y) ^ 2 / n) * n := by
      simp only [u]; field_simp; ring
    rw [e, hBu]
    have : 14 * u * (l2 (x - y) ^ 2 / n) * n = 14 * u * l2 (x - y) ^ 2 := by field_simp
    rw [this]
    nlinarith
  nlinarith

end TwoChoices

end ReportFacts

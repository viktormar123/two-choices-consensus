import ReportFacts.QUpper.LargeCenterQNoise
import ReportFacts.QUpper.TrackingQ
import ReportFacts.QUpper.Completion
import ReportFacts.LargeCenterPath

/-!
# Lemma `lem:largecenter` (A large center) for the `q`-sample chain

Follow a label `i₀` whose center `y_{i₀}` is large at time `H`, and write `X_r = N_{i₀}(r)`, `N = n^{q-1}`,
`b = 3Vℓ` with `ℓ = log n`. Before the first time `T_J` that some group reaches `J = ⌈2Vℓ⌉`:

* `X_{r+1} = X_r + X_r(X_r^{q-1} - D_r)/N + (Z_{r+1} - Z_r)` with the noise `Z` of `group_noiseQ` (`gmeanQ_eq`);
* the centers satisfy `|y_{r+1} - y_r - y_r(y_r^{q-1} - D̄_r)/N| ≤ (3q+1)b^{2q-1}/N²` (`centersQ_step`);
* tracking gives `|D_r - D̄_r| ≤ ℓ^{q-5/4}` (`trackingQ_asymptotic`);
* `|X(X^{q-1} - D) - y(y^{q-1} - D̄)| ≤ (q+1)b^{q-1}|X - y| + b|D - D̄|` (`drift_diff_le`).

The discrete Grönwall inequality (`pathwise_gen`) bounds `|X_H - y_{i₀}(H)|` by
`(δℓ + O(ℓ^{3/4}) + 1)·e^{(q+1)(3V)^{q-1}C}`, below the margin `y_{i₀}(H) - J ≥ Vℓ - 2`. The noise is
`|Z| ≤ δℓ` except with probability `2n^{-κ}` (Bernstein, one-round variance `≤ 2b^q/N` since `D ≤ b^{q-1}` below
`T_J`), and tracking fails with probability `O(ℓ²/n)`.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace ReportFacts.QSample

open ReportFacts.QUpper ReportFacts.CentersQ

/-- **The pathwise Grönwall bound.** If `X_{r+1} = X_r + F_r + (Z_{r+1} - Z_r)`,
`|y_{r+1} - y_r - G_r| ≤ ε`, `|F_r - G_r| ≤ L|X_r - y_r| + κ` for `r < R`, `X_0 = y_0`, `Z_0 = 0` and
`|Z_r| ≤ ζ` for `r ≤ R`, then `|X_r - y_r| ≤ (ζ + R(κ + ε))(1 + L)^r` for `r ≤ R`. -/
theorem pathwise_gen {X y F G Z : ℕ → ℝ} {L κ ε ζ : ℝ} (hL : 0 ≤ L) (hκε : 0 ≤ κ + ε) {R : ℕ}
    (hX : ∀ r < R, X (r + 1) = X r + F r + (Z (r + 1) - Z r))
    (hy : ∀ r < R, |y (r + 1) - y r - G r| ≤ ε)
    (hFG : ∀ r < R, |F r - G r| ≤ L * |X r - y r| + κ)
    (h0 : X 0 = y 0) (hZ0 : Z 0 = 0) (hZ : ∀ r ≤ R, |Z r| ≤ ζ) :
    ∀ r ≤ R, |X r - y r| ≤ (ζ + R * (κ + ε)) * (1 + L) ^ r := by
  set e : ℕ → ℝ := fun r => X r - y r
  have hstep : ∀ r < R, |e (r + 1) - e r - (Z (r + 1) - Z r)| ≤ L * |e r| + (κ + ε) := by
    intro r hr
    have hrepr : e (r + 1) - e r - (Z (r + 1) - Z r) = (F r - G r) - (y (r + 1) - y r - G r) := by
      simp only [e, hX r hr]; ring
    rw [hrepr]
    calc |(F r - G r) - (y (r + 1) - y r - G r)| ≤ |F r - G r| + |y (r + 1) - y r - G r| := abs_sub _ _
      _ ≤ (L * |e r| + κ) + ε := add_le_add (hFG r hr) (hy r hr)
      _ = L * |e r| + (κ + ε) := by ring
  have hsumbd : ∀ r ≤ R, |e r| ≤ (ζ + R * (κ + ε)) + L * ∑ v ∈ range r, |e v| := by
    intro r hr
    have htel : e r = Z r + ∑ v ∈ range r, (e (v + 1) - e v - (Z (v + 1) - Z v)) := by
      rw [sum_sub_distrib, sum_range_sub, sum_range_sub (fun v => Z v)]
      simp only [e, h0, hZ0]; ring
    calc |e r| ≤ |Z r| + ∑ v ∈ range r, |e (v + 1) - e v - (Z (v + 1) - Z v)| := by
          rw [htel]; exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
      _ ≤ ζ + ∑ v ∈ range r, (L * |e v| + (κ + ε)) := by
          gcongr with v hv
          · exact hZ r hr
          exact hstep v (by have := mem_range.1 hv; omega)
      _ = ζ + r * (κ + ε) + L * ∑ v ∈ range r, |e v| := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]; ring
      _ ≤ (ζ + R * (κ + ε)) + L * ∑ v ∈ range r, |e v| := by
          gcongr
  exact ReportFacts.discrete_gronwall (a := fun r => |e r|) hL hsumbd

/-- **The drift difference.** For `X, y ∈ [0,b]`, `0 ≤ D ≤ b^{q-1}` and `q ≥ 2`,
`|X(X^{q-1} - D) - y(y^{q-1} - D̄)| ≤ (q+1)b^{q-1}|X - y| + b|D - D̄|`. -/
lemma drift_diff_le {q : ℕ} (hq : 2 ≤ q) {X y D Dbar b : ℝ} (hX0 : 0 ≤ X) (hXb : X ≤ b) (hy0 : 0 ≤ y)
    (hyb : y ≤ b) (hD0 : 0 ≤ D) (hDb : D ≤ b ^ (q - 1)) :
    |X * (X ^ (q - 1) - D) - y * (y ^ (q - 1) - Dbar)|
      ≤ (q + 1) * b ^ (q - 1) * |X - y| + b * |D - Dbar| := by
  have hq1 : q = q - 1 + 1 := by omega
  have hpow : ∀ z : ℝ, z * z ^ (q - 1) = z ^ q := fun z => by
    conv_rhs => rw [hq1, pow_succ']
  have hrepr : X * (X ^ (q - 1) - D) - y * (y ^ (q - 1) - Dbar)
      = (X ^ q - y ^ q) - (X - y) * D - y * (D - Dbar) := by
    rw [← hpow X, ← hpow y]; ring
  rw [hrepr]
  have h1 := (abs_pow_sub_pow_le' hq hX0 hy0 hXb hyb).1
  have h2 : |(X - y) * D| ≤ b ^ (q - 1) * |X - y| := by
    rw [abs_mul, abs_of_nonneg hD0, mul_comm]
    exact mul_le_mul_of_nonneg_right hDb (abs_nonneg _)
  have h3 : |y * (D - Dbar)| ≤ b * |D - Dbar| := by
    rw [abs_mul, abs_of_nonneg hy0]
    exact mul_le_mul_of_nonneg_right hyb (abs_nonneg _)
  calc |(X ^ q - y ^ q) - (X - y) * D - y * (D - Dbar)|
      ≤ |X ^ q - y ^ q| + |(X - y) * D| + |y * (D - Dbar)| := by
        exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ q * b ^ (q - 1) * |X - y| + b ^ (q - 1) * |X - y| + b * |D - Dbar| := by
        gcongr
    _ = (q + 1) * b ^ (q - 1) * |X - y| + b * |D - Dbar| := by ring

variable (n : ℕ)

/-- The first time some group has at least `J` members (`⊤` if none). -/
noncomputable def hitTau (J : ℕ) (ω : ℕ → Config n) : ℕ∞ := by
  classical
  exact if h : ∃ t, ∃ i, J ≤ size n i (ω t) then (Nat.find h : ℕ∞) else ⊤

lemma lt_hitTau_iff (J : ℕ) (ω : ℕ → Config n) (t : ℕ) :
    (t : ℕ∞) < hitTau n J ω ↔ ∀ s ≤ t, ∀ i, size n i (ω s) < J := by
  classical
  unfold hitTau
  split_ifs with h
  · rw [ENat.natCast_lt_natCast, Nat.lt_find_iff]
    simp only [not_exists, not_le]
  · push Not at h
    exact ⟨fun _ s _ => h s, fun _ => ENat.natCast_lt_top t⟩

lemma hitTau_adapted (J : ℕ) (t : ℕ) :
    MeasurableSet[TwoChoices.hist n t] {ω | (t : ℕ∞) < hitTau n J ω} := by
  have hset : {ω | (t : ℕ∞) < hitTau n J ω}
      = ⋂ s, ⋂ (_ : s ≤ t), {ω | ω s ∈ {c : Config n | ∀ i, size n i c < J}} := by
    ext ω; simp [lt_hitTau_iff]
  rw [hset]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun hs =>
    TwoChoices.coord_mem_adapted_le n _ hs

variable [NeZero n] (q : ℕ) [NeZero q]

set_option maxHeartbeats 1000000 in
/-- **Lemma `lem:largecenter` at power `q`, explicit form.** Let `q ≥ 2`, `N = n^{q-1}`, let `y` solve the
`q`-center equations on `[0,H]` from the initial counts, with every center at most `b` on `[0,H]`, and `J ≤ J'`,
`J ≤ b`. Suppose tracking with window `w` up to the first hit of `J'` fails with probability at most `E`. If the
Grönwall error is below the margin, `(ζ + H(bw/N + (3q+1)b^{2q-1}/N²))(1 + (q+1)b^{q-1}/N)^H < y_{i₀}(H) - J`,
then `ℙ(T_J > H) ≤ E + 2exp(-ζ²/(2(H·2b^q/N + ζ/3)))`. -/
theorem largecenter_hitQ (hq : 2 ≤ q) (c₀ : Config n) (y : Fin n → ℝ → ℝ) {H J J' : ℕ} (hH : 1 ≤ H)
    {b ζ w E : ℝ} (hb : 0 < b) (hζ : 0 < ζ) (hw : 0 ≤ w) (hy : IsCentersQ (n : ℝ) q (H : ℝ) y)
    (hy0 : ∀ i, y i 0 = size n i c₀) (hyb : ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ i, y i t ≤ b)
    (hJJ : J ≤ J') (hJb : (J : ℝ) ≤ b)
    (htr : (chain n q c₀).real {ω | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < J') ∧
        w < |dcoll n q (ω t) - DbarQ (n : ℝ) q y t|} ≤ E) (i₀ : Fin n)
    (hgap : (ζ + H * (b * w / (n : ℝ) ^ (q - 1) + (3 * q + 1) * b ^ (2 * q - 1) / ((n : ℝ) ^ (q - 1)) ^ 2))
        * (1 + (q + 1) * b ^ (q - 1) / (n : ℝ) ^ (q - 1)) ^ H < y i₀ H - J) :
    (chain n q c₀).real {ω | ∀ t ≤ H, ∀ i, size n i (ω t) < J}
      ≤ E + 2 * exp (-(ζ ^ 2 / (2 * (H * (2 * b ^ q / (n : ℝ) ^ (q - 1)) + 1 * ζ / 3)))) := by
  set μ := chain n q c₀
  set N : ℝ := (n : ℝ) ^ (q - 1) with hNdef
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hN : 0 < N := pow_pos hn _
  have hq1 : 1 ≤ q := by omega
  have hIcc : ∀ r : ℕ, r ≤ H → (r : ℝ) ∈ Set.Icc (0 : ℝ) H := fun r hr =>
    ⟨Nat.cast_nonneg r, by exact_mod_cast hr⟩
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) H, ∀ i, 0 ≤ y i t := fun t ht i =>
    centersQ_nonneg hy i (by rw [hy0]; exact Nat.cast_nonneg _) t ht
  have hmass0 : ∑ i, y i 0 = n := by simp_rw [hy0]; exact TwoChoices.sum_size n c₀
  have hmass : ∀ t ∈ Set.Icc (0 : ℝ) H, ∑ i, y i t = n := centersQ_mass hq1 hy hn.ne' hmass0
  set ε := (3 * q + 1) * b ^ (2 * q - 1) / N ^ 2
  have hstep : ∀ r : ℕ, r < H → ∀ i,
      |y i (r + 1) - y i r - y i r * (y i r ^ (q - 1) - DbarQ (n : ℝ) q y r) / N| ≤ ε := by
    intro r hr i
    have hr1 : (r : ℝ) + 1 ≤ H := by exact_mod_cast hr
    have hsub : ∀ s ∈ Set.Icc (r : ℝ) (r + 1), s ∈ Set.Icc (0 : ℝ) H := fun s hs =>
      ⟨(Nat.cast_nonneg r).trans hs.1, hs.2.trans hr1⟩
    exact centersQ_step hq hy hn (Nat.cast_nonneg r) hr1
      (fun s hs j => ⟨hnn s (hsub s hs) j, hyb s (hsub s hs) j⟩) (fun s hs => hmass s (hsub s hs)) i
  -- The noise.
  set τ := hitTau n J
  set Vr := 2 * b ^ q / N
  have hV : ∀ (ω : ℕ → Config n) (t : ℕ), (t : ℕ∞) < τ ω → gvarQ n q i₀ (ω t) ≤ Vr := by
    intro ω t ht
    have hgood := (lt_hitTau_iff n J ω t).1 ht t le_rfl
    have hxb : ∀ k, (size n k (ω t) : ℝ) ≤ b := fun k =>
      (by exact_mod_cast (hgood k).le : (size n k (ω t) : ℝ) ≤ J).trans hJb
    have hD := dcoll_le n q (hxb)
    have hx0 : (0 : ℝ) ≤ size n i₀ (ω t) := Nat.cast_nonneg _
    have hxq : (size n i₀ (ω t) : ℝ) ^ q ≤ b ^ q := pow_le_pow_left₀ hx0 (hxb i₀) q
    have hxD : (size n i₀ (ω t) : ℝ) * dcoll n q (ω t) ≤ b ^ q := by
      have hb' : b * b ^ (q - 1) = b ^ q := by
        conv_rhs => rw [show q = q - 1 + 1 by omega, pow_succ']
      rw [← hb']
      exact mul_le_mul (hxb i₀) hD (by
        unfold dcoll; positivity) hb.le
    refine (gvarQ_le n q (ω t) i₀).trans ?_
    rw [div_le_div_iff_of_pos_right hN]
    linarith
  have hV0 : 0 < Vr := by positivity
  have hplus := group_noiseQ n q c₀ i₀ (s := 1) (by norm_num) hV0 τ (hitTau_adapted n J) hV hζ hH
  have hminus := group_noiseQ n q c₀ i₀ (s := -1) (by norm_num) hV0 τ (hitTau_adapted n J) hV hζ hH
  set E1 := {ω : ℕ → Config n | ∃ t ≤ H, (∀ s ≤ t, ∀ i, size n i (ω s) < J') ∧
        w < |dcoll n q (ω t) - DbarQ (n : ℝ) q y t|}
  set E2 := {ω : ℕ → Config n | ∃ t : ℕ, t ≤ H ∧ (t : ℕ∞) ≤ τ ω ∧ ζ ≤ gnoiseQ n q i₀ 1 t ω}
  set E3 := {ω : ℕ → Config n | ∃ t : ℕ, t ≤ H ∧ (t : ℕ∞) ≤ τ ω ∧ ζ ≤ gnoiseQ n q i₀ (-1) t ω}
  have hincl : {ω | ∀ t ≤ H, ∀ i, size n i (ω t) < J} ≤ᵐ[μ] (E1 ∪ E2 ∪ E3 : Set _) := by
    filter_upwards [chain_start n q c₀] with ω hω0 (hω : ∀ t ≤ H, ∀ i, size n i (ω t) < J)
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    simp only [E1, E2, E3, Set.mem_ofPred_eq, not_exists, not_and, not_lt, not_le] at h1 h2 h3
    have htr : ∀ r ≤ H, |dcoll n q (ω r) - DbarQ (n : ℝ) q y r| ≤ w := fun r hr =>
      h1 r hr fun s hs i => (hω s (hs.trans hr) i).trans_le hJJ
    have hτ : ∀ r ≤ H, (r : ℕ∞) ≤ τ ω := fun r hr =>
      le_of_lt ((lt_hitTau_iff n J ω r).2 fun s hs => hω s (hs.trans hr))
    have hZ : ∀ r ≤ H, |gnoiseQ n q i₀ 1 r ω| ≤ ζ := fun r hr => by
      have hp := h2 r hr (hτ r hr)
      have hm := h3 r hr (hτ r hr)
      have e : gnoiseQ n q i₀ (-1) r ω = -gnoiseQ n q i₀ 1 r ω := by simp [gnoiseQ]
      rw [e] at hm
      exact abs_le.2 ⟨by linarith, hp.le⟩
    have hxb : ∀ r ≤ H, ∀ k, (size n k (ω r) : ℝ) ≤ b := fun r hr k =>
      (by exact_mod_cast (hω r hr k).le : (size n k (ω r) : ℝ) ≤ J).trans hJb
    have hpath := pathwise_gen (X := fun r => (size n i₀ (ω r) : ℝ)) (y := fun r => y i₀ r)
      (F := fun r => (size n i₀ (ω r) : ℝ) * ((size n i₀ (ω r) : ℝ) ^ (q - 1) - dcoll n q (ω r)) / N)
      (G := fun r => y i₀ r * (y i₀ r ^ (q - 1) - DbarQ (n : ℝ) q y r) / N)
      (Z := fun r => gnoiseQ n q i₀ 1 r ω) (L := (q + 1) * b ^ (q - 1) / N) (κ := b * w / N) (ε := ε)
      (ζ := ζ) (R := H) (by positivity) (by positivity)
      (fun r hr => by
        simp only [gnoiseQ, sum_range_succ, one_mul]
        rw [gmeanQ_eq]
        ring)
      (fun r hr => by push_cast; exact hstep r hr i₀)
      (fun r hr => by
        rw [← sub_div, abs_div, abs_of_pos hN, div_le_iff₀ hN]
        have hd := drift_diff_le hq (Nat.cast_nonneg _) (hxb r hr.le i₀) (hnn r (hIcc r hr.le) i₀)
          (hyb r (hIcc r hr.le) i₀) (by unfold dcoll; positivity) (dcoll_le n q (hxb r hr.le))
          (Dbar := DbarQ (n : ℝ) q y r)
        have hw' : b * |dcoll n q (ω r) - DbarQ (n : ℝ) q y r| ≤ b * w :=
          mul_le_mul_of_nonneg_left (htr r hr.le) hb.le
        calc |↑(size n i₀ (ω r)) * (↑(size n i₀ (ω r)) ^ (q - 1) - dcoll n q (ω r))
              - y i₀ ↑r * (y i₀ ↑r ^ (q - 1) - DbarQ (↑n) q y ↑r)|
            ≤ (q + 1) * b ^ (q - 1) * |(size n i₀ (ω r) : ℝ) - y i₀ r| + b * w := by linarith
          _ = ((q + 1) * b ^ (q - 1) / N * |(size n i₀ (ω r) : ℝ) - y i₀ r| + b * w / N) * N := by
              field_simp)
      (by simp only [hω0, hy0, Nat.cast_zero]) (by simp [gnoiseQ]) hZ H le_rfl
    have hXH : (size n i₀ (ω H) : ℝ) < J := by exact_mod_cast hω H le_rfl i₀
    have := (abs_le.1 hpath).1
    linarith
  calc μ.real {ω | ∀ t ≤ H, ∀ i, size n i (ω t) < J}
      ≤ μ.real (E1 ∪ E2 ∪ E3) := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hincl)
    _ ≤ μ.real E1 + μ.real E2 + μ.real E3 :=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ E + exp (-(ζ ^ 2 / (2 * (H * Vr + 1 * ζ / 3)))) + exp (-(ζ ^ 2 / (2 * (H * Vr + 1 * ζ / 3)))) :=
        add_le_add (add_le_add htr hplus) hminus
    _ = _ := by ring

end ReportFacts.QSample

namespace ReportFacts.QSample

open ReportFacts.QUpper ReportFacts.CentersQ Filter

set_option maxHeartbeats 4000000 in
/-- **Lemma `lem:largecenter` at power `q`, asymptotic form.** Fix `q ≥ 2` and `V, C ≥ 1`. There are `κ > 0` and
`n₀` such that for `n ≥ n₀` the following holds. Let `1 ≤ H ≤ C·(n/log n)^{q-1}` and let `y` solve the `q`-center
equations on `[0,H]` from the initial counts, with every center at most `3V log n` on `[0,H]` and
`y_{i₀}(H) ≥ 3V log n - 1`. Then some group reaches `⌈2V log n⌉` by time `H` except with probability at most
`16C(3V+2)^{q+1}(log n)²/n + 2n^{-κ}`. -/
theorem largecenter_asymptoticQ (q : ℕ) [NeZero q] (hq : 2 ≤ q) (V C : ℝ) (hV : 1 ≤ V) (hC : 1 ≤ C) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ [NeZero n] (c₀ : Config n) (y : Fin n → ℝ → ℝ) (H : ℕ)
      (i₀ : Fin n), 1 ≤ H → (H : ℝ) ≤ C * ((n : ℝ) / log n) ^ (q - 1) → IsCentersQ (n : ℝ) q (H : ℝ) y →
      (∀ i, y i 0 = size n i c₀) → (∀ t ∈ Set.Icc (0 : ℝ) H, ∀ i, y i t ≤ 3 * V * log n) →
      3 * V * log n - 1 ≤ y i₀ H →
      (chain n q c₀).real {ω | ∀ t ≤ H, ∀ i, size n i (ω t) < ⌈2 * V * log n⌉₊}
        ≤ 16 * C * (3 * V + 2) ^ (q + 1) * log n ^ 2 / n + 2 * (n : ℝ) ^ (-κ) := by
  have hq1 : 1 ≤ q := by omega
  set K := exp ((q + 1) * (3 * V) ^ (q - 1) * C) with hKdef
  have hK0 : 0 < K := exp_pos _
  set δ := V / (4 * K)
  have hδ : 0 < δ := by positivity
  set κ := δ ^ 2 / (2 * (2 * C * (3 * V) ^ q + δ / 3))
  have hκ : 0 < κ := by positivity
  set A := (3 * q + 1) * (3 * V) ^ (2 * q - 1) * C
  have hA : 0 < A := by positivity
  set M := max (max 1 (2 * (K + 2) / V + 1)) ((12 * K * C) ^ 4)
  obtain ⟨n₁, hn₁⟩ := trackingQ_asymptotic q hq (3 * V) C (by linarith) hC
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 ((TwoChoices.eventually_le_log M).and
    (eventually_log_pow_le q (c := 1 / A) (by positivity)))
  refine ⟨κ, hκ, max n₁ n₂, fun n hn _ c₀ y H i₀ hH1 hH hy hy0 hyb hyH => ?_⟩
  obtain ⟨hM, hpow⟩ := hn₂ n (le_of_max_le_right hn)
  have htrack := hn₁ n (le_of_max_le_left hn) c₀ y H hH hy hy0 hyb
  set ℓ := log n
  have hM1 : 1 ≤ ℓ := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM2 : 2 * (K + 2) / V + 1 ≤ ℓ := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM3 : (12 * K * C) ^ 4 ≤ ℓ := (le_max_right _ _).trans hM
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hM1
  set N : ℝ := (n : ℝ) ^ (q - 1) with hNdef
  have hN : 0 < N := pow_pos hnpos _
  have hnN : (n : ℝ) ≤ N := le_self_pow₀ hn1 (by omega)
  -- `P = H/N` with `P·ℓ^{q-1} ≤ C`.
  set P := (H : ℝ) / N
  have hP0 : 0 ≤ P := by positivity
  have hP : P * ℓ ^ (q - 1) ≤ C := by
    have h1 : (H : ℝ) * ℓ ^ (q - 1) ≤ C * N := by
      rw [div_pow] at hH
      rw [← le_div_iff₀ (pow_pos hℓ0 _)]
      calc (H : ℝ) ≤ C * (N / ℓ ^ (q - 1)) := hH
        _ = C * N / ℓ ^ (q - 1) := by ring
    calc P * ℓ ^ (q - 1) = H * ℓ ^ (q - 1) / N := by simp only [P]; ring
      _ ≤ C * N / N := by gcongr
      _ = C := by field_simp
  set b := 3 * V * ℓ
  have hb : 0 < b := by positivity
  set J := ⌈2 * V * ℓ⌉₊
  have hJ : (J : ℝ) ≤ 2 * V * ℓ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hJb : (J : ℝ) ≤ b := by simp only [b]; nlinarith
  have hJJ : J ≤ ⌈(3 * V + 1) * ℓ⌉₊ := Nat.ceil_mono (by nlinarith)
  -- The window `w = ℓ^{q-5/4} = ℓ^{q-1}·ρ` with `ρ = ℓ^{-1/4} ≤ 1/(12KC)`.
  set w := ℓ ^ ((q : ℝ) - 5 / 4)
  set r := ℓ ^ ((1 : ℝ) / 4)
  have hr0 : 0 < r := rpow_pos_of_pos hℓ0 _
  have hr4 : r ^ 4 = ℓ := by
    rw [← rpow_natCast, ← rpow_mul hℓ0.le]; norm_num
  have hr : 12 * K * C ≤ r := by
    by_contra h
    push Not at h
    have : r ^ 4 < (12 * K * C) ^ 4 := pow_lt_pow_left₀ h hr0.le (by norm_num)
    linarith
  have hw : w = ℓ ^ (q - 1) * r⁻¹ := by
    have he : (q : ℝ) - 5 / 4 = ((q - 1 : ℕ) : ℝ) + -((1 : ℝ) / 4) := by
      rw [Nat.cast_sub hq1]; push_cast; ring
    simp only [w, r]
    rw [he, rpow_add hℓ0, rpow_natCast, rpow_neg hℓ0.le]
  have hw0 : 0 ≤ w := rpow_nonneg hℓ0.le _
  have hbq : ∀ k : ℕ, b ^ k = (3 * V) ^ k * ℓ ^ k := fun k => by simp only [b]; rw [mul_pow]
  -- The Grönwall factor.
  have hfac : (1 + (q + 1) * b ^ (q - 1) / N) ^ H ≤ K := by
    have hHL : (H : ℝ) * ((q + 1) * b ^ (q - 1) / N) ≤ (q + 1) * (3 * V) ^ (q - 1) * C := by
      rw [hbq]
      calc (H : ℝ) * ((q + 1) * ((3 * V) ^ (q - 1) * ℓ ^ (q - 1)) / N)
          = (q + 1) * (3 * V) ^ (q - 1) * (P * ℓ ^ (q - 1)) := by simp only [P]; ring
        _ ≤ (q + 1) * (3 * V) ^ (q - 1) * C := by gcongr
    calc (1 + (q + 1) * b ^ (q - 1) / N) ^ H ≤ exp ((q + 1) * b ^ (q - 1) / N) ^ H :=
          pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ((q + 1) * b ^ (q - 1) / N)]) H
      _ = exp (H * ((q + 1) * b ^ (q - 1) / N)) := by rw [← exp_nat_mul]
      _ ≤ K := exp_le_exp.2 hHL
  -- The tracking term and the Euler error.
  have hHw : (H : ℝ) * (b * w / N) ≤ 3 * V * C * ℓ * r⁻¹ := by
    rw [hw]
    calc (H : ℝ) * (b * (ℓ ^ (q - 1) * r⁻¹) / N) = 3 * V * ℓ * r⁻¹ * (P * ℓ ^ (q - 1)) := by
          simp only [P, b]; ring
      _ ≤ 3 * V * ℓ * r⁻¹ * C := by gcongr
      _ = 3 * V * C * ℓ * r⁻¹ := by ring
  have hHe : (H : ℝ) * ((3 * q + 1) * b ^ (2 * q - 1) / N ^ 2) ≤ 1 := by
    have he : 2 * q - 1 = q + (q - 1) := by omega
    rw [hbq, he, pow_add ℓ q (q - 1)]
    calc (H : ℝ) * ((3 * q + 1) * ((3 * V) ^ (q + (q - 1)) * (ℓ ^ q * ℓ ^ (q - 1))) / N ^ 2)
        = (3 * q + 1) * (3 * V) ^ (q + (q - 1)) * ℓ ^ q * (P * ℓ ^ (q - 1)) / N := by
          simp only [P]; field_simp
      _ ≤ (3 * q + 1) * (3 * V) ^ (q + (q - 1)) * ℓ ^ q * C / N := by gcongr
      _ = A * ℓ ^ q / N := by simp only [A]; rw [← he]; ring
      _ ≤ 1 := by
          rw [div_le_one hN]
          have : A * ℓ ^ q ≤ n := by
            have h := hpow
            rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hA] at h
            linarith
          linarith
  -- The gap.
  set ζ := δ * ℓ
  have hρ : K * (3 * V * C * ℓ * r⁻¹) ≤ V / 4 * ℓ := by
    have h1 : r⁻¹ ≤ (12 * K * C)⁻¹ := inv_anti₀ (by positivity) hr
    calc K * (3 * V * C * ℓ * r⁻¹) ≤ K * (3 * V * C * ℓ * (12 * K * C)⁻¹) := by gcongr
      _ = V / 4 * ℓ := by field_simp; ring
  have hK2 : K + 2 < V / 2 * ℓ := by
    have h : 2 * (K + 2) / V ≤ ℓ - 1 := by linarith
    rw [div_le_iff₀ (by linarith)] at h; nlinarith
  have hgap : (ζ + H * (b * w / N + (3 * q + 1) * b ^ (2 * q - 1) / N ^ 2))
      * (1 + (q + 1) * b ^ (q - 1) / N) ^ H < y i₀ H - J := by
    have hin0 : 0 ≤ ζ + H * (b * w / N + (3 * q + 1) * b ^ (2 * q - 1) / N ^ 2) := by positivity
    have hinner : ζ + H * (b * w / N + (3 * q + 1) * b ^ (2 * q - 1) / N ^ 2)
        ≤ δ * ℓ + 3 * V * C * ℓ * r⁻¹ + 1 := by rw [mul_add]; linarith
    calc (ζ + H * (b * w / N + (3 * q + 1) * b ^ (2 * q - 1) / N ^ 2)) * (1 + (q + 1) * b ^ (q - 1) / N) ^ H
        ≤ (δ * ℓ + 3 * V * C * ℓ * r⁻¹ + 1) * K := mul_le_mul hinner hfac (by positivity) (by positivity)
      _ = V / 4 * ℓ + K * (3 * V * C * ℓ * r⁻¹) + K := by simp only [δ]; field_simp
      _ < V * ℓ - 2 := by linarith
      _ ≤ y i₀ H - J := by linarith
  have hit := largecenter_hitQ n q hq c₀ y hH1 hb (by positivity : 0 < ζ) hw0 hy hy0 hyb hJJ hJb htrack i₀ hgap
  refine hit.trans (add_le_add le_rfl ?_)
  rw [rpow_def_of_pos hnpos]
  gcongr 2 * exp ?_
  set D0 := 2 * (2 * C * (3 * V) ^ q + δ / 3)
  have hD0 : 0 < D0 := by positivity
  have hden : 2 * (H * (2 * b ^ q / N) + 1 * ζ / 3) ≤ ℓ * D0 := by
    have hq' : q = 1 + (q - 1) := by omega
    have : (H : ℝ) * (2 * b ^ q / N) ≤ 2 * C * (3 * V) ^ q * ℓ := by
      rw [hbq]
      calc (H : ℝ) * (2 * ((3 * V) ^ q * ℓ ^ q) / N) = 2 * (3 * V) ^ q * ℓ * (P * ℓ ^ (q - 1)) := by
            simp only [P]
            conv_lhs => rw [hq', pow_add ℓ, pow_one]
            rw [← hq']
            ring
        _ ≤ 2 * (3 * V) ^ q * ℓ * C := by gcongr
        _ = 2 * C * (3 * V) ^ q * ℓ := by ring
    simp only [D0, ζ]; nlinarith
  have hden0 : 0 < 2 * (H * (2 * b ^ q / N) + 1 * ζ / 3) := by positivity
  rw [mul_neg, neg_le_neg_iff]
  calc ℓ * κ = ζ ^ 2 / (ℓ * D0) := by simp only [ζ, κ, D0]; field_simp
    _ ≤ ζ ^ 2 / (2 * (H * (2 * b ^ q / N) + 1 * ζ / 3)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden0 hden

end ReportFacts.QSample

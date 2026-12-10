import ReportFacts.QUpper.TiltQAsymp
import ReportFacts.QUpper.CentersQ
import ReportFacts.QUpper.ShortClockQ

/-!
# Lemma `lem:tilt` (Growing excess) at power `q`

`tiltQ` is the statement for the `q`-sample chain, `q ≥ 3`: for `K ≥ 1`, `C₁ ≥ 0`, `U > 𝒞_q` and
`ρ > (𝒞_q/U)^{1/(q-1)}`, for all large `n`, the chain that moves by the kernels `kernelExpQ` with schedule
`d_t = D̄_t + (log n)^{q-5/4}` and target `J ≤ K log n`, started at `j₀ = y_{i₀}(0) ∈ [1, J)`, reaches `J`
within `H = ⌊U·(n/log n)^{q-1}⌋` steps with probability at least `n^{-ρ}`, provided the centers stay below
`K log n` and `D̄_t ≤ y_{i₀}(t)^{q-1} + C₁(log n)^{q-2}`.

The proof is that of `tilt` (`Tilt.lean`): the explicit form `tilt_explicit_q` applied to the center path
`y_t = y_{i₀}(t)`, `D_t = D̄_t` with `M = K log n`, the scale `s = (log n)^{3/4}` and the window
`w = (log n)^{q-2}·s`; the price bound `price_boundQ`; the clock bound `short_clock_q` through
`excess_ge_clockq` and `time_boundQ`; and the error bound `error_boundQ`.
-/

open Real Filter MeasureTheory ProbabilityTheory

namespace ReportFacts.TiltQ

open ReportFacts.QSample
open ReportFacts.QUpper (clockq short_clock_q)
open ReportFacts.Tilt (ev_log_pow ev_le_log combine n_pos)

set_option maxHeartbeats 2000000 in
/-- `tiltQ` at one `n`, given the eventual inequalities and the clock bound of Lemma `lem:shortclock`. -/
theorem tilt_atQ {q : ℕ} [NeZero q] (hq : 3 ≤ q) {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]
    {K C₁ U c κ δ ρ : ℝ} (hK : 1 ≤ K) (hC₁ : 0 ≤ C₁) (hc : 0 < c) (hcU : c < U) (hδ : 0 < δ)
    (hκρ : κ + 3 * δ ≤ ρ) (hκ1 : κ + 4 * δ ≤ 1)
    (E1 : 1 ≤ log n) (E2 : 100 * q * K ^ q * log n ^ q ≤ (n : ℝ))
    (E3 : ((exp ((4 * q + 4) * U * K ^ (q - 1)) * U * (1 + 16 * q * K ^ q) + 2 * U * K * (C₁ + 1)
          + ((q : ℝ) - 1) * U * K ^ (q - 1)) / δ) ^ 4 ≤ log n)
    (E4 : (2 * c + 1) * K * log n ^ q ≤ (U - c) * n)
    (E5 : 2 * exp (exp ((4 * q + 4) * U * K ^ (q - 1))) ≤ (n : ℝ) ^ δ)
    (E6 : 9 * U * K ^ (2 * q) * log n ^ (q + 1) ≤ (n : ℝ) ^ δ)
    {J : ℕ}
    (hclock : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (E : ℕ → Ω → ℝ), (∀ j, Measurable (E j)) →
      iIndepFun E P → (∀ j, P.map (E j) = expMeasure 1) →
        (n : ℝ) ^ (-κ - δ) ≤ P.real {ω | clockq q E 1 J ω ≤ c / log n ^ (q - 1)})
    (y : ι → ℝ → ℝ) (i₀ : ι) (j₀ : ℕ)
    (hy : CentersQ.IsCentersQ (n : ℝ) q (⌊U * ((n : ℝ) / log n) ^ (q - 1)⌋₊ : ℝ) y) (h0 : ∀ i, 0 ≤ y i 0)
    (hmass : ∑ i, y i 0 = n)
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) ⌊U * ((n : ℝ) / log n) ^ (q - 1)⌋₊, ∀ i, y i t ≤ K * log n)
    (hJ : (J : ℝ) ≤ K * log n) (hstart : y i₀ 0 = j₀) (hj₁ : 1 ≤ j₀) (hjJ : j₀ < J)
    (hDy : ∀ t : ℕ, t ≤ ⌊U * ((n : ℝ) / log n) ^ (q - 1)⌋₊ →
      CentersQ.DbarQ (n : ℝ) q y t ≤ y i₀ t ^ (q - 1) + C₁ * log n ^ (q - 2)) :
    (n : ℝ) ^ (-ρ) ≤ 1 - avoidQ (n := n) (q := q) J ⌊U * ((n : ℝ) / log n) ^ (q - 1)⌋₊
      (fun t => CentersQ.DbarQ (n : ℝ) q y t + log n ^ ((q : ℝ) - 5 / 4))
      ⌊U * ((n : ℝ) / log n) ^ (q - 1)⌋₊ j₀ := by
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hn : (0 : ℝ) < n := n_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = log (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H, H = ⌊U * ((n : ℝ) / ℓ) ^ (q - 1)⌋₊ := ⟨_, rfl⟩
  rw [← hℓ] at E1 E2 E3 E4 E6 hclock hy hL hJ hDy ⊢
  rw [← hHdef] at hy hL hDy ⊢
  set A := exp ((4 * q + 4) * U * K ^ (q - 1)) with hA
  set Q := A * U * (1 + 16 * q * K ^ q) + 2 * U * K * (C₁ + 1) + ((q : ℝ) - 1) * U * K ^ (q - 1) with hQ
  have hU0 : 0 < U := hc.trans hcU
  have hℓ0 : 0 < ℓ := by linarith
  have hK0 : 0 ≤ K := by linarith
  -- `s = ℓ^{3/4}`, `r = ℓ^{1/4}` and the window `w = ℓ^{q-2}·s`
  obtain ⟨r, hr⟩ : ∃ r, r = ℓ ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, s = ℓ ^ ((3 : ℝ) / 4) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr]; exact one_le_rpow E1 (by norm_num)
  have hr4 : r ^ 4 = ℓ := by rw [hr, ← rpow_mul_natCast hℓ0.le]; norm_num
  have hsr : s = r ^ 3 := by rw [hsdef, hr, ← rpow_mul_natCast hℓ0.le]; norm_num
  have hs1 : 1 ≤ s := by rw [hsr]; exact one_le_pow₀ hr1
  have hs0 : 0 < s := by linarith
  have hsℓ : s ≤ ℓ := by
    rw [hsr, ← hr4]; exact pow_le_pow_right₀ hr1 (by norm_num)
  have hℓs : ℓ ≤ s ^ 2 := by
    rw [hsr, ← hr4, ← pow_mul]; exact pow_le_pow_right₀ hr1 (by norm_num)
  have hweq : ℓ ^ ((q : ℝ) - 5 / 4) = ℓ ^ (q - 2) * s := by
    rw [hsdef, ← rpow_natCast, ← rpow_add hℓ0]
    congr 1
    rw [Nat.cast_sub hq2]; push_cast; ring
  rw [hweq]
  set w := ℓ ^ (q - 2) * s with hw
  have hℓq2 : 1 ≤ ℓ ^ (q - 2) := one_le_pow₀ E1
  have hw1 : 1 ≤ w := one_le_mul_of_one_le_of_one_le hℓq2 hs1
  -- `M = Kℓ`
  set M := K * ℓ with hM
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hK E1
  have hM0 : 0 ≤ M := by linarith
  have hℓK : ℓ ≤ M := le_mul_of_one_le_left hℓ0.le hK
  have hwP : w ≤ M ^ (q - 1) := by
    have h1 : w ≤ ℓ ^ (q - 2) * ℓ := mul_le_mul_of_nonneg_left hsℓ (by positivity)
    have h2 : ℓ ^ (q - 2) * ℓ = ℓ ^ (q - 1) := by rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]
    have h3 : ℓ ^ (q - 1) ≤ M ^ (q - 1) := pow_le_pow_left₀ hℓ0.le hℓK _
    linarith
  have hMq : M ^ q = K ^ q * ℓ ^ q := by rw [hM, mul_pow]
  have hMMq : M ≤ M ^ q := le_self_pow₀ hM1 (by omega)
  have hM2q : M ^ 2 ≤ M ^ q := pow_le_pow_right₀ hM1 (by omega)
  have hnN : (n : ℝ) ≤ (n : ℝ) ^ (q - 1) := le_self_pow₀ hn1 (by omega)
  have hE2 : 100 * q * M ^ q ≤ n := by rw [hMq]; linarith
  have hMqn : M ^ q ≤ n := by nlinarith
  have hnM : 12 * q * M ^ q ≤ (n : ℝ) ^ (q - 1) := by
    have : 12 * q * M ^ q ≤ 100 * q * M ^ q := by
      have : 0 ≤ (q : ℝ) * M ^ q := by positivity
      nlinarith
    linarith
  have hnM2 : 3 * M ^ 2 ≤ n := by nlinarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hJn2 : 2 * (J : ℝ) ≤ n := by nlinarith
  have hJn : J < n := by
    have : (J : ℝ) < n := by
      linarith [(by exact_mod_cast hjJ : (j₀ : ℝ) < J), (by exact_mod_cast hj₁ : (1 : ℝ) ≤ j₀)]
    exact_mod_cast this
  have hJ1 : 1 ≤ J := by omega
  -- the horizon
  have hG : ((n : ℝ) / ℓ) ^ (q - 1) = (n : ℝ) ^ (q - 1) / ℓ ^ (q - 1) := div_pow _ _ _
  have hHle : (H : ℝ) ≤ U * ((n : ℝ) ^ (q - 1) / ℓ ^ (q - 1)) := by
    rw [hHdef, ← hG]; exact Nat.floor_le (by positivity)
  have hHlt : U * ((n : ℝ) ^ (q - 1) / ℓ ^ (q - 1)) < H + 1 := by
    rw [hHdef, ← hG]; exact Nat.lt_floor_add_one _
  have hHL : (H : ℝ) * ℓ ^ (q - 1) ≤ U * (n : ℝ) ^ (q - 1) := by
    have := mul_le_mul_of_nonneg_right hHle (by positivity : (0 : ℝ) ≤ ℓ ^ (q - 1))
    rw [show U * ((n : ℝ) ^ (q - 1) / ℓ ^ (q - 1)) * ℓ ^ (q - 1) = U * (n : ℝ) ^ (q - 1) by
      field_simp] at this
    exact this
  -- the center path
  have hmemH : ∀ t : ℕ, t < H → (t : ℝ) ∈ Set.Icc (0 : ℝ) H := fun t ht =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast ht.le⟩
  have hnn : ∀ t : ℕ, t < H → ∀ j, 0 ≤ y j t := fun t ht j =>
    CentersQ.centersQ_nonneg hy j (h0 j) t (hmemH t ht)
  have hmass' := CentersQ.centersQ_mass hq1 hy hn.ne' hmass
  have hpath : ∀ t < H, 0 ≤ y i₀ t ∧ y i₀ t ≤ M := fun t ht => ⟨hnn t ht i₀, hL t (hmemH t ht) i₀⟩
  have hDpath : ∀ t < H, 0 ≤ CentersQ.DbarQ (n : ℝ) q y t ∧ CentersQ.DbarQ (n : ℝ) q y t ≤ M ^ (q - 1) :=
    fun t ht => CentersQ.dbarQ_mem hq1 hn (fun j => ⟨hnn t ht j, hL t (hmemH t ht) j⟩)
      (hmass' t (hmemH t ht))
  have hstep : ∀ t < H, |y i₀ ((t + 1 : ℕ) : ℝ) - y i₀ t
      - y i₀ t * (y i₀ t ^ (q - 1) - CentersQ.DbarQ (n : ℝ) q y t) / (n : ℝ) ^ (q - 1)|
      ≤ (3 * q + 1) * M ^ (2 * q - 1) / ((n : ℝ) ^ (q - 1)) ^ 2 := by
    intro t ht
    have hsub : Set.Icc (t : ℝ) (t + 1) ⊆ Set.Icc (0 : ℝ) H :=
      Set.Icc_subset_Icc (Nat.cast_nonneg _) (by exact_mod_cast ht)
    have := CentersQ.centersQ_step hq2 hy hn (t := t) (b := M) (Nat.cast_nonneg _) (by exact_mod_cast ht)
      (fun s' hs' j => ⟨CentersQ.centersQ_nonneg hy j (h0 j) s' (hsub hs'), hL s' (hsub hs') j⟩)
      (fun s' hs' => hmass' s' (hsub hs')) i₀
    push_cast
    exact this
  -- the explicit form
  have hmain := tilt_explicit_q (n := n) (q := q) (J := J) (H := H) (j₀ := j₀)
    (yc := fun t => y i₀ t) (Dt := fun t => CentersQ.DbarQ (n : ℝ) q y t) (M := M) (w := w) (s := s)
    (C₁ := C₁ * ℓ ^ (q - 2)) hq2 hM1 hw1 hwP hs0 (by positivity) hJ hnM hnM2 hMqn hstart hj₁ hjJ hpath hDpath
    (fun t ht => hDy t ht.le) hstep
  -- the price of the bulk
  have hprice := price_boundQ (q := q) (N := (n : ℝ) ^ (q - 1)) (H := H) hq (by positivity) E1 hK hU0.le hC₁
    hs1 hℓs hHL
  rw [← hA, ← hM, ← hw] at hprice
  rw [← hQ] at hprice
  have hQr : Q ≤ δ * r := by
    have : Q / δ ≤ r := by
      by_contra hlt
      push Not at hlt
      have : r ^ 4 < (Q / δ) ^ 4 := pow_lt_pow_left₀ hlt (by linarith) (by norm_num)
      linarith
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have hQs : Q * s ≤ δ * ℓ := by
    rw [hsr, ← hr4]
    have := mul_le_mul_of_nonneg_right hQr (by positivity : (0 : ℝ) ≤ r ^ 3)
    linarith [show δ * r * r ^ 3 = δ * r ^ 4 by ring]
  have hX : exp (-A) * (n : ℝ) ^ (-δ) ≤ exp (-(alphaQ q ((n : ℝ) ^ (q - 1)) M s H 0
      + H * BcQ q ((n : ℝ) ^ (q - 1)) M w s (C₁ * ℓ ^ (q - 2)) H)) := by
    rw [rpow_def_of_pos hn, ← hℓ, ← exp_add]
    exact exp_le_exp.mpr (by linarith)
  -- the excess
  have hY : (n : ℝ) ^ (-κ - δ) ≤ excQ q n J H 1 := by
    haveI := isProbabilityMeasure_expMeasure (r := 1) one_pos
    obtain ⟨Ω, _, P, E, hmeas, hlaw, hind, hP⟩ := exists_iid ℕ (expMeasure 1)
    refine (hclock Ω P E hmeas hind (fun j => (hlaw j).map_eq)).trans ?_
    refine excess_ge_clockq (by omega) hJ1 hJn hmeas hind (fun j => (hlaw j).map_eq) ?_
    rw [Nat.cast_sub hJn.le]
    exact time_boundQ hq2 hn1 E1 hc hJ0 hJn2 hJ hK0 hHlt E4
  -- the error terms
  have hZ := error_boundQ hq2 hn1 E1 hK0 hU0.le hHL
  exact combine hn1 hδ hκρ hκ1 hX hY hZ E6 E5 hmain

/-- `𝒞_q > 0` for `q ≥ 2`. -/
lemma C_pos {q : ℕ} (hq : 2 ≤ q) : 0 < ReportFacts.C q := by
  unfold ReportFacts.C
  have h1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h2 := ReportFacts.QUpper.Iq_pos hq
  positivity

/-- **Lemma `lem:tilt` (Growing excess) at power `q`.** Fix an integer `q ≥ 3`, `K ≥ 1`, `C₁ ≥ 0`, `U > 𝒞_q`
and `ρ > (𝒞_q/U)^{1/(q-1)}`, and put `H = ⌊U·(n/log n)^{q-1}⌋`. For all large `n` (depending only on `q`, `K`,
`C₁`, `U`, `ρ`) the following holds. Let `y` be `q`-centers on `[0, H]` (nonnegative start, total mass `n`)
that stay below `K log n`, let `J ≤ K log n`, and let `i₀` be a group with `j₀ = y_{i₀}(0)`, `1 ≤ j₀ < J` and
`D̄_t ≤ y_{i₀}(t)^{q-1} + C₁(log n)^{q-2}` at all integers `0 ≤ t ≤ H`. Then the chain that moves by the
kernels `kernelExpQ` with target `J` and schedule `d_t = D̄_t + (log n)^{q-5/4}`, started at `j₀`, reaches `J`
within `H` steps with probability at least `n^{-ρ}`. -/
theorem tiltQ {q : ℕ} [NeZero q] (hq : 3 ≤ q) {K C₁ U ρ : ℝ} (hK : 1 ≤ K) (hC₁ : 0 ≤ C₁)
    (hU : ReportFacts.C q < U) (hρ : (ReportFacts.C q / U) ^ (1 / ((q : ℝ) - 1)) < ρ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n] {ι : Type*} [Fintype ι] (y : ι → ℝ → ℝ) (i₀ : ι) (J j₀ : ℕ),
      CentersQ.IsCentersQ (n : ℝ) q (⌊U * ((n : ℝ) / log n) ^ (q - 1)⌋₊ : ℝ) y → (∀ i, 0 ≤ y i 0) →
      ∑ i, y i 0 = n →
      (∀ t ∈ Set.Icc (0 : ℝ) ⌊U * ((n : ℝ) / log n) ^ (q - 1)⌋₊, ∀ i, y i t ≤ K * log n) →
      (J : ℝ) ≤ K * log n → y i₀ 0 = j₀ → 1 ≤ j₀ → j₀ < J →
      (∀ t : ℕ, t ≤ ⌊U * ((n : ℝ) / log n) ^ (q - 1)⌋₊ →
        CentersQ.DbarQ (n : ℝ) q y t ≤ y i₀ t ^ (q - 1) + C₁ * log n ^ (q - 2)) →
      (n : ℝ) ^ (-ρ) ≤ 1 - avoidQ (n := n) (q := q) J ⌊U * ((n : ℝ) / log n) ^ (q - 1)⌋₊
        (fun t => CentersQ.DbarQ (n : ℝ) q y t + log n ^ ((q : ℝ) - 5 / 4))
        ⌊U * ((n : ℝ) / log n) ^ (q - 1)⌋₊ j₀ := by
  have hq2 : 2 ≤ q := by omega
  have hC0 := C_pos hq2
  have hU0 : 0 < U := hC0.trans hU
  set p := 1 / ((q : ℝ) - 1) with hp
  have hp0 : 0 < p := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    rw [hp]; apply div_pos one_pos; linarith
  set f : ℝ → ℝ := fun x => (ReportFacts.C q / x) ^ p with hf
  have hfU1 : f U < 1 := by
    simp only [hf]
    exact rpow_lt_one (by positivity) ((div_lt_one hU0).2 hU) hp0
  set m := min ρ 1 with hm
  have hfm : f U < m := lt_min hρ hfU1
  have hcont : ContinuousAt f U :=
    (continuousAt_const.div continuousAt_id hU0.ne').rpow_const (Or.inr hp0.le)
  have ev1 : ∀ᶠ x in nhds U, f x < m := hcont.eventually (Iio_mem_nhds hfm)
  have ev2 : ∀ᶠ x in nhds U, ReportFacts.C q < x := Ioi_mem_nhds hU
  obtain ⟨c, ⟨hfc, hCc⟩, hcU⟩ := ((ev1.and ev2).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : Set.Iio U ∈ nhdsWithin U (Set.Iio U))).exists
  have hcU : c < U := hcU
  have hc0 : 0 < c := hC0.trans hCc
  set κ := f c with hκ
  have hκ1 : κ < 1 := hfc.trans_le (min_le_right _ _)
  have hκρ : κ < ρ := hfc.trans_le (min_le_left _ _)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (min 1 ρ - κ) / 4 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; have := lt_min hκ1 hκρ; linarith
  have hδ1 : κ + 4 * δ ≤ 1 := by rw [hδ]; linarith [min_le_left 1 ρ]
  have hδρ : κ + 3 * δ ≤ ρ := by rw [hδ]; linarith [min_le_right 1 ρ]
  obtain ⟨n₁, hn₁⟩ := short_clock_q hq2 hc0 hδ0
  set A := exp ((4 * q + 4) * U * K ^ (q - 1)) with hA
  set Q := A * U * (1 + 16 * q * K ^ q) + 2 * U * K * (C₁ + 1) + ((q : ℝ) - 1) * U * K ^ (q - 1) with hQ
  have ev : ∀ᶠ n : ℕ in atTop, n₁ ≤ n ∧ 1 ≤ log n ∧ 100 * q * K ^ q * log n ^ q ≤ (n : ℝ) ^ (1 : ℝ) ∧
      (Q / δ) ^ 4 ≤ log n ∧ (2 * c + 1) * K / (U - c) * log n ^ q ≤ (n : ℝ) ^ (1 : ℝ) ∧
      2 * exp A * log n ^ 0 ≤ (n : ℝ) ^ δ ∧ 9 * U * K ^ (2 * q) * log n ^ (q + 1) ≤ (n : ℝ) ^ δ :=
    (eventually_ge_atTop n₁).and <| (ev_le_log 1).and <| (ev_log_pow _ q one_pos).and <| (ev_le_log _).and <|
      (ev_log_pow _ q one_pos).and <| (ev_log_pow _ 0 hδ0).and (ev_log_pow _ (q + 1) hδ0)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ev
  refine ⟨n₀, fun n hn _ ι _ y i₀ J j₀ hy h0 hmass hL hJ hstart hj₁ hjJ hDy => ?_⟩
  obtain ⟨E0, E1, E2, E3, E4, E5, E6⟩ := hn₀ n hn
  rw [rpow_one] at E2 E4
  rw [pow_zero, mul_one] at E5
  have hUc : 0 < U - c := by linarith
  have E4' : (2 * c + 1) * K * log n ^ q ≤ (U - c) * n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hUc] at E4
    linarith
  refine tilt_atQ (κ := κ) hq hK hC₁ hc0 hcU hδ0 hδρ hδ1 E1 E2 E3 E4' E5 E6 ?_ y i₀ j₀ hy h0 hmass hL hJ
    hstart hj₁ hjJ hDy
  intro Ω _ P E hmeas hind hlaw
  exact hn₁ n E0 P E hmeas hind hlaw J

end ReportFacts.TiltQ

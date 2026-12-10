import ReportFacts.Completion.Statements

/-!
# L9: one `D`-stage (`Stage_of_stmt`)

From `D ≥ x`, within `K = ⌈A n log n/x⌉` rounds, `D ≥ min(1.01x, n)` except with probability `n^{-4}`.

The failure event is covered by a union of bad events, each of probability at most `n^{-7}`:
* `E_D`: `D` falls below `0.99x` before reaching `1.01x` (L3, `DLow_stmt`);
* `E_B(i,t)`, `t ≤ T_s`: `N_i(t) ≥ 2x` and `D` stays in the window for `T_b` more rounds (L5 at the fixed time
  `t`, via the Markov property);
* `E_S(i,j)`: the pair `i, j` stays in `pairSet` for `T_s` rounds (L8);
* `E_W(j,t)`, `t ≤ T_s`: `N_j(t) ≤ 0.9x`, `D` stays in the window for `T_v` more rounds and `N_j(t+T_v) > 0`
  (L4 at the fixed time `t`);
* the null set where an extinct opinion comes back (I3c).
Outside all of them, every pair has an empty member at time `T_s + T_v`, so there is consensus (D2), so `D = n`
(D1), which contradicts the failure event. The bad events are fixed-time events, so the Markov property at a
deterministic time suffices (`strong_markov_le` with a constant stopping time).
-/

open Real MeasureTheory ProbabilityTheory Filter Set

namespace ReportFacts.CompletionProof

open TwoChoices

section

variable {n : ℕ} [NeZero n]

/-- Markov property at a fixed time `t`, as a bound. -/
lemma stage_fixed_markov (c₀ : Config n) (t : ℕ) (S : Set (Config n)) {B : Set (ℕ → Config n)}
    (hB : MeasurableSet B) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ c ∈ S, (chain n c).real B ≤ δ) :
    (chain n c₀).real {ω | ω t ∈ S ∧ shift n t ω ∈ B} ≤ δ := by
  have h := strong_markov_le n c₀ (fun _ => t) (fun s => MeasurableSet.const (t = s)) S hB hδ0 hδ t
  refine le_trans (measureReal_mono ?_) h
  intro ω hω
  exact ⟨le_rfl, hω⟩

omit [NeZero n] in
lemma stage_meas_coord (P : Config n → Prop) (k : ℕ) : MeasurableSet {ω : ℕ → Config n | P (ω k)} :=
  (measurable_pi_apply k) (DiscreteMeasurableSpace.forall_measurableSet {c | P c})

omit [NeZero n] in
lemma stage_meas_window (x : ℝ) (K : ℕ) :
    MeasurableSet {ω : ℕ → Config n | ∀ k ≤ K, inRange n x (ω k)} := by
  have : {ω : ℕ → Config n | ∀ k ≤ K, inRange n x (ω k)}
      = ⋂ k, ⋂ (_ : k ≤ K), {ω | inRange n x (ω k)} := by ext; simp
  rw [this]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => stage_meas_coord _ k

omit [NeZero n] in
lemma stage_meas_vanish (x : ℝ) (j : Fin n) (K : ℕ) :
    MeasurableSet {ω : ℕ → Config n | 0 < size n j (ω K) ∧ ∀ k ≤ K, inRange n x (ω k)} :=
  (stage_meas_coord (fun c => 0 < size n j c) K).inter (stage_meas_window x K)

/-- `D ≤ n`. -/
lemma stage_collision_le (c : Config n) : collision n c ≤ n := by
  refine collision_le_of_lt fun i => ?_
  have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun v => c v = i)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

/-- The deterministic inclusion: outside all bad events, the failure event is impossible. -/
lemma stage_incl (hCI : ConsIff_stmt) (hCP : ConsOfPairs_stmt) {x : ℝ} {Ts Tv Tb K : ℕ}
    (hK : Ts + Tv + Tb ≤ K) (ω : ℕ → Config n)
    (hfail : ∀ k ≤ K, collision n (ω k) < min (1.01 * x) n)
    (hD : ¬ ∃ t ≤ K, collision n (ω t) < 0.99 * x ∧ ∀ s < t, collision n (ω s) < 1.01 * x)
    (hB : ∀ i, ∀ t ≤ Ts, ¬ (2 * x ≤ (size n i (ω t) : ℝ) ∧ ∀ k ≤ Tb, inRange n x (ω (t + k))))
    (hS : ∀ i j, i ≠ j → ¬ ∀ k ≤ Ts, ω k ∈ pairSet n x i j)
    (hW : ∀ j, ∀ t ≤ Ts, ¬ ((size n j (ω t) : ℝ) ≤ 0.9 * x ∧ 0 < size n j (ω (t + Tv)) ∧
      ∀ k ≤ Tv, inRange n x (ω (t + k))))
    (habs : ∀ k t s, t ≤ s → size n k (ω t) = 0 → size n k (ω s) = 0) : False := by
  have hR : ∀ k ≤ K, inRange n x (ω k) := by
    intro k hk
    refine ⟨?_, (hfail k hk).trans_le (min_le_left _ _)⟩
    by_contra h
    push Not at h
    exact hD ⟨k, hk, h, fun s hs => (hfail s (by omega)).trans_le (min_le_left _ _)⟩
  have hsm : ∀ i, ∀ t ≤ Ts, (size n i (ω t) : ℝ) < 2 * x := by
    intro i t ht
    by_contra h
    push Not at h
    exact hB i t ht ⟨h, fun k hk => hR _ (by omega)⟩
  have hzero : ∀ i j, i ≠ j → size n i (ω (Ts + Tv)) = 0 ∨ size n j (ω (Ts + Tv)) = 0 := by
    intro i j hij
    have h := hS i j hij
    push Not at h
    obtain ⟨k, hk, hk'⟩ := h
    have hone : ∀ m, (size n m (ω k) : ℝ) ≤ 0.9 * x → size n m (ω (Ts + Tv)) = 0 := by
      intro m hm
      have h0 : size n m (ω (k + Tv)) = 0 := by
        by_contra h0
        exact hW m k hk ⟨hm, Nat.pos_of_ne_zero h0, fun l hl => hR _ (by omega)⟩
      exact habs m _ _ (by omega) h0
    simp only [pairSet, Set.mem_ofPred_eq, not_and_or, not_lt] at hk'
    rcases hk' with h | h | h | h | h
    · exact Or.inl (hone i h)
    · exact Or.inr (hone j h)
    · exact absurd (hsm i k hk) (not_lt.2 h)
    · exact absurd (hsm j k hk) (not_lt.2 h)
    · exact absurd (hR k (by omega)) h
  have hcons := hCP n (ω (Ts + Tv)) hzero
  have h1 := (hCI n (ω (Ts + Tv))).2 hcons
  have h2 := (hfail (Ts + Tv) (by omega)).trans_le (min_le_right _ _)
  linarith

/-- Ceiling arithmetic: three windows fit in the stage horizon when `n log n / x ≥ 1`. -/
lemma stage_ceil_sum {As Av Ab u : ℝ} (hAs : 0 < As) (hAv : 0 < Av) (hAb : 0 < Ab) (hu : 1 ≤ u) :
    ⌈As * u⌉₊ + ⌈Av * u⌉₊ + ⌈Ab * u⌉₊ ≤ ⌈(As + Av + Ab + 3) * u⌉₊ := by
  have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ As * u)
  have h2 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ Av * u)
  have h3 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ Ab * u)
  have h4 := Nat.le_ceil ((As + Av + Ab + 3) * u)
  have : ((⌈As * u⌉₊ + ⌈Av * u⌉₊ + ⌈Ab * u⌉₊ : ℕ) : ℝ) < ⌈(As + Av + Ab + 3) * u⌉₊ := by
    push_cast
    nlinarith
  exact_mod_cast this.le

/-- The final count: `(1 + 2n(T+1) + n²) n^{-7} ≤ n^{-4}` for `T ≤ n`, `n ≥ 5`. -/
lemma stage_count {N T : ℝ} (hN : 5 ≤ N) (hT : T ≤ N) :
    (N ^ 7)⁻¹ + N * (T + 1) * (N ^ 7)⁻¹ + N * N * (N ^ 7)⁻¹ + N * (T + 1) * (N ^ 7)⁻¹ + 0
      ≤ (N ^ 4)⁻¹ := by
  have hN0 : 0 < N := by linarith
  have hpoly : 1 + 2 * N * (T + 1) + N * N ≤ N ^ 3 := by nlinarith
  have he : 0 ≤ (N ^ 7)⁻¹ := by positivity
  have hid : (N ^ 4)⁻¹ = N ^ 3 * (N ^ 7)⁻¹ := by field_simp
  rw [hid]
  nlinarith

end

theorem stage_of_proved : Stage_of_stmt := by
  intro hCI hCP hAbs hDLow hVan hBig hPB
  obtain ⟨Av, hAv, Cv, hCv, nv, hnv⟩ := hVan
  obtain ⟨Ab, hAb, Cb, hCb, nb, hnb⟩ := hBig
  obtain ⟨As, hAs, Cs, hCs, ns, hns⟩ := hPB
  have hA0 : 0 < As + Av + Ab + 3 := by linarith
  obtain ⟨Cd, hCd, nd, hnd⟩ := hDLow _ hA0
  refine ⟨As + Av + Ab + 3, hA0, max (max Cs Cv) (max (max Cb Cd) As),
    lt_max_of_lt_right (lt_max_of_lt_right hAs), max (max ns nv) (max (max nb nd) 5), ?_⟩
  intro n hn _ x hx c hc
  -- bookkeeping on `n` and `x`
  have hns' : ns ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnv' : nv ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnb' : nb ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hnd' : nd ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn
  have hn5 : 5 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn5r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ log n := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog2 : 0 ≤ log n ^ 2 := sq_nonneg _
  have hC : ∀ C', C' ≤ max (max Cs Cv) (max (max Cb Cd) As) → C' * log n ^ 2 ≤ x := fun C' h =>
    le_trans (mul_le_mul_of_nonneg_right h hlog2) hx
  have hxs := hC Cs (le_trans (le_max_left _ _) (le_max_left _ _))
  have hxv := hC Cv (le_trans (le_max_right _ _) (le_max_left _ _))
  have hxb := hC Cb (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hxd := hC Cd (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hxa := hC As (le_trans (le_max_right _ _) (le_max_right _ _))
  have hxpos : 0 < x := by
    have : 0 < log n ^ 2 := by positivity
    exact lt_of_lt_of_le (mul_pos hAs this) hxa
  have hxn : x ≤ n := le_trans hc (stage_collision_le c)
  set u := (n : ℝ) * log n / x with hu
  have hu1 : 1 ≤ u := by
    rw [hu, le_div_iff₀ hxpos, one_mul]
    nlinarith
  have hform : ∀ B : ℝ, B * n * log n / x = B * u := fun B => by rw [hu]; ring
  set Ts := ⌈As * n * log n / x⌉₊ with hTs
  set Tv := ⌈Av * n * log n / x⌉₊ with hTv
  set Tb := ⌈Ab * n * log n / x⌉₊ with hTb
  set K := ⌈(As + Av + Ab + 3) * n * log n / x⌉₊ with hK
  have hKsum : Ts + Tv + Tb ≤ K := by
    rw [hTs, hTv, hTb, hK, hform, hform, hform, hform]
    exact stage_ceil_sum hAs hAv hAb hu1
  have hTsn : (Ts : ℝ) ≤ n := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ As * n * log n / x)
    have h2 : As * n * log n / x ≤ n := by
      rw [div_le_iff₀ hxpos]
      have : As * log n ≤ As * log n ^ 2 := by
        have : log n ≤ log n ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left this hAs.le
      nlinarith
    have h3 : (Ts : ℝ) < (n : ℝ) + 1 := by rw [hTs]; linarith
    have h4 : Ts < n + 1 := by exact_mod_cast h3
    exact_mod_cast Nat.lt_succ_iff.1 h4
  -- the events
  set μ := chain n c with hμ
  set e : ℝ := ((n : ℝ) ^ 7)⁻¹ with he
  have he0 : 0 ≤ e := by positivity
  set Bb : Set (ℕ → Config n) := {ω | ∀ k ≤ Tb, inRange n x (ω k)} with hBb
  set Bv : Fin n → Set (ℕ → Config n) :=
    fun j => {ω | 0 < size n j (ω Tv) ∧ ∀ k ≤ Tv, inRange n x (ω k)} with hBv
  set ED : Set (ℕ → Config n) := {ω | ∃ t ≤ K,
    collision n (ω t) < 0.99 * x ∧ ∀ s < t, collision n (ω s) < 1.01 * x} with hED
  set EB : Fin n × ℕ → Set (ℕ → Config n) :=
    fun p => {ω | ω p.2 ∈ {c | 2 * x ≤ (size n p.1 c : ℝ)} ∧ shift n p.2 ω ∈ Bb} with hEB
  set ES : Fin n × Fin n → Set (ℕ → Config n) :=
    fun p => {ω | p.1 ≠ p.2 ∧ ∀ k ≤ Ts, ω k ∈ pairSet n x p.1 p.2} with hES
  set EW : Fin n × ℕ → Set (ℕ → Config n) :=
    fun p => {ω | ω p.2 ∈ {c | (size n p.1 c : ℝ) ≤ 0.9 * x} ∧ shift n p.2 ω ∈ Bv p.1} with hEW
  set I : Finset (Fin n × ℕ) := Finset.univ ×ˢ Finset.range (Ts + 1) with hI
  set N : Set (ℕ → Config n) :=
    {ω | ¬ ∀ k t s, t ≤ s → size n k (ω t) = 0 → size n k (ω s) = 0} with hN
  -- bounds
  have hPD : μ.real ED ≤ e := hnd n hnd' x hxd c hc
  have hPB : ∀ p, μ.real (EB p) ≤ e := fun p =>
    stage_fixed_markov c p.2 _ (stage_meas_window x Tb) he0 fun c' hc' => hnb n hnb' x hxb p.1 c' hc'
  have hPW : ∀ p, μ.real (EW p) ≤ e := fun p =>
    stage_fixed_markov c p.2 _ (stage_meas_vanish x p.1 Tv) he0
      fun c' hc' => hnv n hnv' x hxv p.1 c' hc'
  have hPS : ∀ p, μ.real (ES p) ≤ e := fun p => by
    by_cases hij : p.1 = p.2
    · have : ES p = ∅ := by
        ext ω
        simp only [hES, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd hij h
      rw [this, measureReal_empty]
      exact he0
    · refine le_trans (measureReal_mono ?_) (hns n hns' x hxs p.1 p.2 hij c)
      intro ω hω
      exact hω.2
  have hPN : μ.real N = 0 := by
    have hae : ∀ᵐ ω ∂μ, ∀ k t s, t ≤ s → size n k (ω t) = 0 → size n k (ω s) = 0 :=
      ae_all_iff.2 fun k => hAbs n c k
    rw [measureReal_def, ae_iff.1 hae, ENNReal.toReal_zero]
  have hsumI : ∀ E : Fin n × ℕ → Set (ℕ → Config n), (∀ p, μ.real (E p) ≤ e) →
      μ.real (⋃ p ∈ I, E p) ≤ n * (Ts + 1) * e := fun E hE => by
    refine le_trans (measureReal_biUnion_finset_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun p _ => hE p) ?_
    rw [Finset.sum_const, nsmul_eq_mul, hI, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, Finset.card_range]
    push_cast
    exact le_rfl
  have hsumS : μ.real (⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)), ES p) ≤ n * n * e := by
    refine le_trans (measureReal_biUnion_finset_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun p _ => hPS p) ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact le_rfl
  -- inclusion
  have hsub : {ω | ∀ k ≤ K, collision n (ω k) < min (1.01 * x) n}
      ⊆ ED ∪ (⋃ p ∈ I, EB p) ∪ (⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)), ES p)
        ∪ (⋃ p ∈ I, EW p) ∪ N := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hnot
    have hmemI : ∀ i : Fin n, ∀ t ≤ Ts, (i, t) ∈ I := fun i t ht => by
      rw [hI, Finset.mem_product, Finset.mem_range]
      exact ⟨Finset.mem_univ _, by omega⟩
    refine stage_incl hCI hCP hKsum ω hω h1 ?_ ?_ ?_ (by simpa [hN] using h5)
    · intro i t ht hcon
      exact h2 (Set.mem_iUnion₂.2 ⟨(i, t), hmemI i t ht, hcon⟩)
    · intro i j hij hcon
      exact h3 (Set.mem_iUnion₂.2 ⟨(i, j), Finset.mem_univ _, ⟨hij, hcon⟩⟩)
    · intro j t ht hcon
      exact h4 (Set.mem_iUnion₂.2 ⟨(j, t), hmemI j t ht, hcon⟩)
  calc μ.real {ω | ∀ k ≤ K, collision n (ω k) < min (1.01 * x) n}
      ≤ μ.real (ED ∪ (⋃ p ∈ I, EB p) ∪ (⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)), ES p)
          ∪ (⋃ p ∈ I, EW p) ∪ N) := measureReal_mono hsub
    _ ≤ μ.real ED + μ.real (⋃ p ∈ I, EB p)
          + μ.real (⋃ p ∈ (Finset.univ : Finset (Fin n × Fin n)), ES p)
          + μ.real (⋃ p ∈ I, EW p) + μ.real N := by
        refine le_trans (measureReal_union_le _ _) (add_le_add ?_ le_rfl)
        refine le_trans (measureReal_union_le _ _) (add_le_add ?_ le_rfl)
        refine le_trans (measureReal_union_le _ _) (add_le_add ?_ le_rfl)
        exact measureReal_union_le _ _
    _ ≤ e + n * (Ts + 1) * e + n * n * e + n * (Ts + 1) * e + 0 := by
        gcongr
        · exact hsumI EB hPB
        · exact hsumI EW hPW
        · exact hPN.le
    _ ≤ ((n : ℝ) ^ 4)⁻¹ := stage_count hn5r hTsn

end ReportFacts.CompletionProof

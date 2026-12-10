import ReportFacts.QUpper.WitnessQ
import ReportFacts.QUpper.SupportQFacts

/-!
# The scalar chance in Lemma `lem:supportincrement` at power `q`

The scalar chain of Lemma `lem:witness` (`avoidQ`) with the constant schedule `d_t = J^{q-1}`, `J = m + b`, and a
tilted copy (`qavoidQ`) whose birth probability from the states `j ≥ m - 17b` is raised to `ψ₁ = ((m+20b)/n)^q`.

* `qavoidQ_mgf`: the tilted chain climbs (exponential supermartingale in recursion form).
* `qavoidQ_cs`: the change of measure by Cauchy–Schwarz, one Bernoulli trial at a time:
  `(1 - qavoidQ)² ≤ ρ^{nk}·(1 - avoidQ)`.
* `scalar_hit_lower_q`: from `m - 16b`, the scalar chain reaches `J` within `h` steps with probability at least
  `n^{-1/4}`, when `α = 1/(10⁴q)`, `α²mℓ ≤ b² ≤ 4α²mℓ` and `1 ≤ h·(m/n)^{q-1} ≤ 2`.

This is the port of `scalar_hit_lower` (`SupportIncrement.lean`) to the `q`-sample chain.
-/

open MeasureTheory ProbabilityTheory Real

namespace ReportFacts.QSample

open ReportFacts.SupportQ

/-- The tilted birth probability: `ψ₁` from state `mq` on, `(j/n)^q` below. -/
noncomputable def psiQQ (n q mq : ℕ) (ψ1 : ℝ) (j : ℕ) : ℝ := if mq ≤ j then ψ1 else ((j : ℝ) / n) ^ q

/-- The tilted kernel: births with probability `psiQQ`, holders as in `kernelExpQ` with schedule value `d`. -/
noncomputable def qListQ (n q mq : ℕ) (d ψ1 : ℝ) (j : ℕ) : List ℝ :=
  List.replicate (n - j) (psiQQ n q mq ψ1 j)
    ++ List.replicate j (1 - d / (n : ℝ) ^ (q - 1) + ((j : ℝ) / n) ^ q)

/-- The pairs `(P-probability, Q-probability)` of the trials at state `j`. -/
noncomputable def pairListQ (n q mq : ℕ) (d ψ1 : ℝ) (j : ℕ) : List (ℝ × ℝ) :=
  List.replicate (n - j) ((((j : ℝ) / n) ^ q), psiQQ n q mq ψ1 j)
    ++ List.replicate j ((1 - d / (n : ℝ) ^ (q - 1) + ((j : ℝ) / n) ^ q),
      (1 - d / (n : ℝ) ^ (q - 1) + ((j : ℝ) / n) ^ q))

/-- Avoidance probabilities of `J` for the tilted chain, by backward recursion. -/
noncomputable def qavoidQ (n q J mq : ℕ) (d ψ1 : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun j => if j < J then 1 else 0
  | k + 1 => fun j => if j < J then bexp (qListQ n q mq d ψ1 j) (qavoidQ n q J mq d ψ1 k) else 0

variable {n q : ℕ} [NeZero n] [NeZero q]

omit [NeZero n] [NeZero q] in
lemma pairListQ_fst (mq : ℕ) (d ψ1 : ℝ) (j : ℕ) :
    (pairListQ n q mq d ψ1 j).map Prod.fst
      = List.replicate (n - j) (((j : ℝ) / n) ^ q)
        ++ List.replicate j (1 - d / (n : ℝ) ^ (q - 1) + ((j : ℝ) / n) ^ q) := by
  simp [pairListQ, List.map_replicate]

omit [NeZero n] [NeZero q] in
lemma pairListQ_snd (mq : ℕ) (d ψ1 : ℝ) (j : ℕ) :
    (pairListQ n q mq d ψ1 j).map Prod.snd = qListQ n q mq d ψ1 j := by
  simp [pairListQ, qListQ, List.map_replicate]

omit [NeZero n] [NeZero q] in
lemma pairListQ_length (mq : ℕ) (d ψ1 : ℝ) {j : ℕ} (hj : j ≤ n) : (pairListQ n q mq d ψ1 j).length = n := by
  simp [pairListQ]; omega

lemma qListQ_probs {J mq : ℕ} {d ψ1 : ℝ} (hA : AdmissibleQ n q J d) (hψ0 : 0 ≤ ψ1) (hψ1 : ψ1 ≤ 1)
    {j : ℕ} (hj : j < J) : Probs (qListQ n q mq d ψ1 j) := by
  have hp := hA.p_mem hj
  have hq := hA.q_mem hj
  refine probs_append (probs_replicate ?_ ?_ _) (probs_replicate hq.1 hq.2 _)
  · unfold psiQQ; split_ifs <;> linarith [hp.1]
  · unfold psiQQ; split_ifs <;> linarith [hp.2]

lemma qavoidQ_mem {J mq : ℕ} {d ψ1 : ℝ} (hA : AdmissibleQ n q J d) (hψ0 : 0 ≤ ψ1) (hψ1 : ψ1 ≤ 1) (k j : ℕ) :
    0 ≤ qavoidQ n q J mq d ψ1 k j ∧ qavoidQ n q J mq d ψ1 k j ≤ 1 := by
  induction k generalizing j with
  | zero => simp only [qavoidQ]; split_ifs <;> norm_num
  | succ k ih =>
    simp only [qavoidQ]
    split_ifs with hj
    · exact ⟨bexp_nonneg (qListQ_probs hA hψ0 hψ1 hj) fun i => (ih i).1,
        bexp_le_one (qListQ_probs hA hψ0 hψ1 hj) fun i => (ih i).2⟩
    · norm_num

/-- **The tilted chain climbs.** If from every state `mq ≤ j < J` one tilted step satisfies
`𝔼_Q e^{-λX'} ≤ e^{-λj}·e^K` with `K ≤ 0`, then the tilted chain from `j` avoids `J` for `k` steps with
probability at most `e^{-λ(j - mq + 1)} + e^{λ(J - 1 - j) + kK}`. -/
lemma qavoidQ_mgf {J mq : ℕ} {d ψ1 lam K : ℝ} (hA : AdmissibleQ n q J d) (hψ0 : 0 ≤ ψ1) (hψ1 : ψ1 ≤ 1)
    (hl : 0 ≤ lam) (hK0 : K ≤ 0)
    (hstep : ∀ j, mq ≤ j → j < J →
      bexp (qListQ n q mq d ψ1 j) (fun x => exp (-lam * ((x : ℝ) + 0))) ≤ exp (-lam * j) * exp K)
    (k j : ℕ) :
    qavoidQ n q J mq d ψ1 k j
      ≤ exp (-(lam * ((j : ℝ) - mq + 1))) + exp (lam * ((J : ℝ) - 1 - j) + k * K) := by
  induction k generalizing j with
  | zero =>
    simp only [qavoidQ]
    split_ifs with hj
    · have : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
      have h1 : 1 ≤ exp (lam * ((J : ℝ) - 1 - j) + ((0 : ℕ) : ℝ) * K) := by
        rw [one_le_exp_iff]; push_cast; nlinarith
      linarith [exp_pos (-(lam * ((j : ℝ) - mq + 1)))]
    · positivity
  | succ k ih =>
    simp only [qavoidQ]
    split_ifs with hj
    · by_cases hmq : mq ≤ j
      · set C := exp (lam * ((mq : ℝ) - 1)) + exp (lam * ((J : ℝ) - 1) + k * K)
        have hpt : ∀ x : ℕ, qavoidQ n q J mq d ψ1 k x ≤ C * exp (-lam * ((x : ℝ) + 0)) := fun x => by
          refine (ih x).trans (le_of_eq ?_)
          simp only [C, add_mul, ← exp_add]
          congr 1 <;> congr 1 <;> ring
        have h1 := bexp_mono (qListQ_probs (mq := mq) hA hψ0 hψ1 hj) hpt
        rw [bexp_smul] at h1
        have hC : 0 ≤ C := by positivity
        have h2 := mul_le_mul_of_nonneg_left (hstep j hmq hj) hC
        have e : C * (exp (-lam * j) * exp K)
            = exp (lam * ((mq : ℝ) - 1) + (-lam * j + K))
              + exp (lam * ((J : ℝ) - 1 - j) + ((k + 1 : ℕ) : ℝ) * K) := by
          simp only [C, add_mul, ← exp_add]
          congr 1; congr 1; push_cast; ring
        have h3 : exp (lam * ((mq : ℝ) - 1) + (-lam * j + K)) ≤ exp (-(lam * ((j : ℝ) - mq + 1))) :=
          exp_le_exp.2 (by nlinarith)
        linarith
      · have hlt : (j : ℝ) + 1 ≤ mq := by exact_mod_cast (not_le.1 hmq)
        have h1 : 1 ≤ exp (-(lam * ((j : ℝ) - mq + 1))) := by
          rw [one_le_exp_iff]; nlinarith
        linarith [(qavoidQ_mem (mq := mq) hA hψ0 hψ1 (k + 1) j).2,
          exp_pos (lam * ((J : ℝ) - 1 - j) + ((k + 1 : ℕ) : ℝ) * K),
          show qavoidQ n q J mq d ψ1 (k + 1) j = bexp (qListQ n q mq d ψ1 j) (qavoidQ n q J mq d ψ1 k) by
            simp [qavoidQ, hj]]
    · positivity

omit [NeZero n] [NeZero q] in
lemma avoidQ_const_succ (J H : ℕ) (d : ℝ) (k j : ℕ) :
    avoidQ (n := n) (q := q) J H (fun _ => d) (k + 1) j
      = if j < J then bexp (List.replicate (n - j) (((j : ℝ) / n) ^ q)
          ++ List.replicate j (1 - d / (n : ℝ) ^ (q - 1) + ((j : ℝ) / n) ^ q))
          (avoidQ (n := n) (q := q) J H (fun _ => d) k) else 0 := rfl

/-- **The change of measure along the scalar chain.** If every tilted trial satisfies the one-trial
Cauchy–Schwarz bound with constant `ρ ≥ 1`, then `(1 - qavoidQ k j)² ≤ ρ^{nk}·(1 - avoidQ k j)`. -/
lemma qavoidQ_cs {J mq H : ℕ} {d ψ1 ρ : ℝ} (hA : AdmissibleQ n q J d) (hρ : 1 ≤ ρ)
    (htilt : ∀ j, mq ≤ j → j < J → 0 < ((j : ℝ) / n) ^ q ∧ ((j : ℝ) / n) ^ q < 1 ∧
      1 + (ψ1 - ((j : ℝ) / n) ^ q) ^ 2 / (((j : ℝ) / n) ^ q * (1 - ((j : ℝ) / n) ^ q)) ≤ ρ)
    (k j : ℕ) :
    (1 - qavoidQ n q J mq d ψ1 k j) ^ 2
      ≤ ρ ^ (n * k) * (1 - avoidQ (n := n) (q := q) J H (fun _ => d) k j) := by
  induction k generalizing j with
  | zero =>
    simp only [qavoidQ, avoidQ, mul_zero, pow_zero, one_mul]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [avoidQ_const_succ]
    simp only [qavoidQ]
    split_ifs with hj
    · have hjn : j ≤ n := hj.le.trans hA.J_le
      have hpr := kernel_probs_q hA hj
      have hp := hA.p_mem hj
      have hq := hA.q_mem hj
      have hL : ∀ x ∈ pairListQ n q mq d ψ1 j, 0 ≤ x.1 ∧ x.1 ≤ 1 ∧
          ∀ a b : ℝ, (x.2 * a + (1 - x.2) * b) ^ 2 ≤ ρ * (x.1 * a ^ 2 + (1 - x.1) * b ^ 2) := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · rw [List.eq_of_mem_replicate hx]
          refine ⟨hp.1, hp.2, fun a b => ?_⟩
          simp only [psiQQ]
          split_ifs with hmq
          · obtain ⟨h0, h1, h2⟩ := htilt j hmq hj
            exact cs_pair_tilt h0 h1 h2 a b
          · exact cs_pair_same hp.1 hp.2 hρ a b
        · rw [List.eq_of_mem_replicate hx]
          exact ⟨hq.1, hq.2, fun a b => cs_pair_same hq.1 hq.2 hρ a b⟩
      have hcs := bexp_cs (by linarith) (pairListQ n q mq d ψ1 j) (fun x => 1 - qavoidQ n q J mq d ψ1 k x) hL
      rw [pairListQ_fst, pairListQ_snd, pairListQ_length _ _ _ hjn, bexp_one_sub] at hcs
      have hmono := bexp_mono hpr (f := fun x => (1 - qavoidQ n q J mq d ψ1 k x) ^ 2)
        (g := fun x => ρ ^ (n * k) * (1 - avoidQ (n := n) (q := q) J H (fun _ => d) k x)) (fun x => ih x)
      rw [bexp_smul, bexp_one_sub] at hmono
      have hρn : 0 ≤ ρ ^ n := pow_nonneg (by linarith) n
      calc (1 - bexp (qListQ n q mq d ψ1 j) (qavoidQ n q J mq d ψ1 k)) ^ 2
          ≤ ρ ^ n * bexp _ (fun x => (1 - qavoidQ n q J mq d ψ1 k x) ^ 2) := hcs
        _ ≤ ρ ^ n * (ρ ^ (n * k) * (1 - bexp _ (avoidQ (n := n) (q := q) J H (fun _ => d) k))) :=
            mul_le_mul_of_nonneg_left hmono hρn
        _ = ρ ^ (n * (k + 1)) * (1 - bexp _ (avoidQ (n := n) (q := q) J H (fun _ => d) k)) := by
            rw [← mul_assoc, ← pow_add]; ring_nf
    · simp only [sub_zero, one_pow, mul_one]
      exact one_le_pow₀ hρ

omit [NeZero n] [NeZero q] in
/-- One tilted step in closed form. -/
lemma qListQ_mgf {mq : ℕ} {d ψ1 : ℝ} (lam : ℝ) {j : ℕ} (hmq : mq ≤ j) :
    bexp (qListQ n q mq d ψ1 j) (fun x => exp (-lam * ((x : ℝ) + 0)))
      = (1 - ψ1 + ψ1 * exp (-lam)) ^ (n - j)
        * (1 - (1 - d / (n : ℝ) ^ (q - 1) + ((j : ℝ) / n) ^ q)
          + (1 - d / (n : ℝ) ^ (q - 1) + ((j : ℝ) / n) ^ q) * exp (-lam)) ^ j := by
  rw [bexp_exp, qListQ, psiQQ]
  simp [hmq, List.map_replicate, List.prod_replicate]

/-- The schedule value `J^{q-1}` is admissible, and `d/n^{q-1} = (J/n)^{q-1}`. -/
lemma admissible_pow {J : ℕ} (hJ1 : 1 ≤ J) (hJn : J ≤ n) :
    AdmissibleQ n q J ((J : ℝ) ^ (q - 1)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hJn' : (J : ℝ) ≤ n := by exact_mod_cast hJn
  have hJ1' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  refine ⟨pow_le_pow_left₀ (by positivity) hJn' _, ?_, hJn⟩
  have hq : q = (q - 1) + 1 := by have := NeZero.ne q; omega
  calc ((J : ℝ) - 1) ^ q ≤ (J : ℝ) ^ q := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = J * (J : ℝ) ^ (q - 1) := by rw [hq, pow_succ, Nat.add_sub_cancel]; ring
    _ ≤ n * (J : ℝ) ^ (q - 1) := mul_le_mul_of_nonneg_right hJn' (by positivity)

omit [NeZero n] [NeZero q] in
lemma pow_div_pow_sub {J : ℝ} : J ^ (q - 1) / (n : ℝ) ^ (q - 1) = (J / n) ^ (q - 1) := (div_pow _ _ _).symm

set_option maxHeartbeats 2000000 in
/-- **The scalar trial in the proof of Lemma `lem:supportincrement` at power `q`.** Let `q ≥ 3`,
`α = 1/(10⁴q)`, `ℓ = log n ≥ 10⁹q²`, `1 ≤ b`, `200qb ≤ m`, `α²mℓ ≤ b² ≤ 4α²mℓ`, `2m⁴ ≤ n`, `J = m + b`, and
`1 ≤ h·(m/n)^{q-1} ≤ 2`. Then the scalar chain of Lemma `lem:witness` with the constant schedule
`d_t = J^{q-1}`, started at `m - 16b`, reaches `J` within `h` steps with probability at least `n^{-1/4}`. -/
theorem scalar_hit_lower_q (hq : 3 ≤ q) {m b h : ℕ} (hb1 : (1 : ℝ) ≤ b) (hbm : 200 * q * (b : ℝ) ≤ m)
    (hb2 : (b : ℝ) ^ 2 ≤ 4 * (1 / (10000 * q)) ^ 2 * m * log n)
    (hb2' : (1 / (10000 * q) : ℝ) ^ 2 * m * log n ≤ (b : ℝ) ^ 2) (hℓ : 10 ^ 9 * (q : ℝ) ^ 2 ≤ log n)
    (hmn : 2 * (m : ℝ) ^ 4 ≤ n) (hh1 : 1 ≤ (h : ℝ) * ((m : ℝ) / n) ^ (q - 1))
    (hh2 : (h : ℝ) * ((m : ℝ) / n) ^ (q - 1) ≤ 2) :
    (n : ℝ) ^ (-(1 / 4 : ℝ))
      ≤ 1 - avoidQ (n := n) (q := q) (m + b) h (fun _ => ((m + b : ℕ) : ℝ) ^ (q - 1)) h (m - 16 * b) := by
  set mR : ℝ := (m : ℝ) with hmR
  set bR : ℝ := (b : ℝ) with hbR
  set N : ℝ := (n : ℝ) with hNdef
  set ℓ := log n with hℓdef
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hbm' : 600 * bR ≤ mR := by nlinarith
  have hM0 : 0 < mR := by linarith
  have hB0 : 0 < bR := by linarith
  have hM1 : 1 ≤ mR := by linarith
  have hM2 : mR ^ 2 ≤ N := by
    have : mR ^ 2 ≤ mR ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
    nlinarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hM2
  have hM4 : 4 * mR ≤ N := by nlinarith
  have hJN : mR + bR ≤ N := by nlinarith
  have hJn : m + b ≤ n := by
    have h := hJN
    rw [hmR, hbR, hNdef] at h
    exact_mod_cast h
  set J := m + b with hJdef
  have hJcast : (J : ℝ) = mR + bR := by simp [hJdef, hmR, hbR]
  have hJ1 : 1 ≤ J := by
    have : (1 : ℝ) ≤ J := by rw [hJcast]; linarith
    exact_mod_cast this
  set dJ : ℝ := (J : ℝ) ^ (q - 1) with hdJ
  have hA : AdmissibleQ n q J dJ := admissible_pow hJ1 hJn
  have hdn : dJ / N ^ (q - 1) = ((mR + bR) / N) ^ (q - 1) := by rw [hdJ, pow_div_pow_sub, hJcast]
  -- normalized variables
  set M : ℝ := mR / N with hMdef
  set B : ℝ := bR / N with hBdef
  have hMp : 0 < M := by positivity
  have hBp : 0 < B := by positivity
  have hbmN : 200 * q * B ≤ M := by
    rw [hMdef, hBdef, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hbm hN0.le
  have hMB : M ^ 2 ≤ B := by
    rw [hMdef, hBdef, div_pow, div_le_div_iff₀ (by positivity) hN0]
    nlinarith
  have hM4' : 4 * M ≤ 1 := by
    rw [hMdef, ← mul_div_assoc, div_le_one hN0]; exact hM4
  set u : ℝ := M ^ (q - 1) with hu
  have hu0 : 0 < u := by positivity
  -- The tilt.
  set ψ1 : ℝ := (M + 20 * B) ^ q with hψ1def
  have hψ0 : 0 ≤ ψ1 := by positivity
  have hBM : 600 * B ≤ M := by nlinarith
  have hψ1 : ψ1 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have h17 : 17 * b ≤ m := by
    have : (17 * b : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have h16 : 16 * b ≤ m := by omega
  set mq := m - 17 * b with hmqdef
  have hmqcast : (mq : ℝ) = mR - 17 * bR := by rw [hmqdef, Nat.cast_sub h17]; push_cast; ring
  set k := m - 16 * b with hkdef
  have hkcast : (k : ℝ) = mR - 16 * bR := by rw [hkdef, Nat.cast_sub h16]; push_cast; ring
  set lam : ℝ := bR / mR with hlamdef
  have hl : 0 ≤ lam := by positivity
  have hlamMB : lam = B / M := by rw [hlamdef, hMdef, hBdef]; field_simp
  set K : ℝ := -((n - J : ℕ) : ℝ) * ψ1 * (1 - exp (-lam)) + J * ((J : ℝ) / n) ^ (q - 1) * (exp lam - 1)
    with hKdef
  have hnJcast : ((n - J : ℕ) : ℝ) = N * (1 - M - B) := by
    rw [Nat.cast_sub hJn, hJcast, hMdef, hBdef, ← hNdef]; field_simp; ring
  have hJN' : (J : ℝ) = N * (M + B) := by rw [hJcast, hMdef, hBdef]; field_simp
  have hJn'' : (J : ℝ) / n = M + B := by rw [hJN', ← hNdef]; field_simp
  have hKn : K = N * (-(1 - M - B) * (M + 20 * B) ^ q * (1 - exp (-(B / M)))
      + (M + B) * (M + B) ^ (q - 1) * (exp (B / M) - 1)) := by
    rw [hKdef, hnJcast, hJn'', hJN', ← hlamMB]; ring
  have hKq := KQn hq hBp hbmN hMB hM4'
  have hNBM : N * (B ^ 2 / M) = bR ^ 2 / mR := by rw [hMdef, hBdef]; field_simp
  have hKle : K ≤ -50 * (bR ^ 2 / mR) * u := by
    rw [hKn, ← hNBM]
    have := mul_le_mul_of_nonneg_left hKq hN0.le
    have e : N * (-50 * (B ^ 2 / M) * M ^ (q - 1)) = -50 * (N * (B ^ 2 / M)) * u := by rw [hu]; ring
    linarith
  have hK0 : K ≤ 0 := hKle.trans (by
    have : 0 ≤ bR ^ 2 / mR * u := by positivity
    nlinarith)
  have hstep : ∀ j, mq ≤ j → j < J →
      bexp (qListQ n q mq dJ ψ1 j) (fun x => exp (-lam * ((x : ℝ) + 0))) ≤ exp (-lam * j) * exp K := by
    intro j hmq hj
    rw [qListQ_mgf lam hmq]
    have hqm := hA.q_mem hj
    refine tilted_step_le (q := ((J : ℝ) / n) ^ (q - 1)) hψ0 hψ1 hqm.2 ?_ hl hj.le hJn
    have : dJ / (n : ℝ) ^ (q - 1) = ((J : ℝ) / n) ^ (q - 1) := by rw [hdJ, pow_div_pow_sub]
    rw [this]
    have : 0 ≤ ((j : ℝ) / n) ^ q := by positivity
    linarith
  have hmgf := qavoidQ_mgf hA hψ0 hψ1 hl hK0 hstep h k
  -- The bound under `Q` is at most `1/2`.
  have hα : 10 ≤ bR ^ 2 / mR := by
    rw [le_div_iff₀ hM0]
    have h1 : 10 * mR ≤ (1 / (10000 * q) : ℝ) ^ 2 * mR * ℓ := by
      have e : (1 / (10000 * q) : ℝ) ^ 2 * mR * ℓ = mR * (ℓ / (10 ^ 8 * (q : ℝ) ^ 2)) := by
        field_simp; ring
      rw [e]
      have : 10 ≤ ℓ / (10 ^ 8 * (q : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith
    linarith
  have hhK : (h : ℝ) * K ≤ -50 * (bR ^ 2 / mR) := by
    have h1 : (h : ℝ) * K ≤ (h : ℝ) * (-50 * (bR ^ 2 / mR) * u) :=
      mul_le_mul_of_nonneg_left hKle (Nat.cast_nonneg _)
    have e : (h : ℝ) * (-50 * (bR ^ 2 / mR) * u) = -50 * (bR ^ 2 / mR) * ((h : ℝ) * u) := by ring
    have h2 : 0 ≤ bR ^ 2 / mR := by positivity
    nlinarith
  have ht1 : exp (-(lam * ((k : ℝ) - mq + 1))) ≤ exp (-10) := by
    refine exp_le_exp.2 ?_
    rw [hkcast, hmqcast]
    have : lam * (mR - 16 * bR - (mR - 17 * bR) + 1) = bR ^ 2 / mR + bR / mR := by rw [hlamdef]; ring
    rw [this]
    have : 0 ≤ bR / mR := by positivity
    linarith
  have ht2 : exp (lam * ((J : ℝ) - 1 - k) + h * K) ≤ exp (-10) := by
    refine exp_le_exp.2 ?_
    rw [hkcast, hJcast]
    have : lam * (mR + bR - 1 - (mR - 16 * bR)) = 17 * (bR ^ 2 / mR) - bR / mR := by rw [hlamdef]; ring
    rw [this]
    have : 0 ≤ bR / mR := by positivity
    linarith
  have he10 : exp (-10 : ℝ) ≤ 1 / 4 := by
    have := add_one_le_exp (10 : ℝ)
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith
  have hq_half : qavoidQ n q J mq dJ ψ1 h k ≤ 1 / 2 := by linarith
  -- Cauchy–Schwarz.
  set ρ : ℝ := 1 + 4500 * (q : ℝ) ^ 2 * (B ^ 2 / M) * u with hρdef
  have hρ : 1 ≤ ρ := by
    have : 0 ≤ 4500 * (q : ℝ) ^ 2 * (B ^ 2 / M) * u := by positivity
    linarith
  have htilt : ∀ j, mq ≤ j → j < J → 0 < ((j : ℝ) / n) ^ q ∧ ((j : ℝ) / n) ^ q < 1 ∧
      1 + (ψ1 - ((j : ℝ) / n) ^ q) ^ 2 / (((j : ℝ) / n) ^ q * (1 - ((j : ℝ) / n) ^ q)) ≤ ρ := by
    intro j hmq hj
    have hj1 : mR - 17 * bR ≤ j := by rw [← hmqcast]; exact_mod_cast hmq
    have hj2 : (j : ℝ) ≤ mR + bR := by rw [← hJcast]; exact_mod_cast hj.le
    have hu1 : M - 17 * B ≤ (j : ℝ) / n := by
      rw [hMdef, hBdef, mul_div_assoc', div_sub_div_same]; exact div_le_div_of_nonneg_right hj1 hN0.le
    have hu2 : (j : ℝ) / n ≤ M + B := by
      rw [hMdef, hBdef, ← add_div]; exact div_le_div_of_nonneg_right hj2 hN0.le
    exact tilt_ratio_n hq hBp hbmN hM4' hu1 hu2
  have hcs := qavoidQ_cs (H := h) hA hρ htilt h k
  have hρpow : ρ ^ (n * h) ≤ exp (0.004 * ℓ) := by
    have h1 := ReportFacts.one_add_pow_le_exp (x := 4500 * (q : ℝ) ^ 2 * (B ^ 2 / M) * u) (by positivity) (n * h)
    refine h1.trans (exp_le_exp.2 ?_)
    push_cast
    have e : N * h * (4500 * (q : ℝ) ^ 2 * (B ^ 2 / M) * u)
        = 4500 * (q : ℝ) ^ 2 * (N * (B ^ 2 / M)) * ((h : ℝ) * u) := by ring
    rw [e, hNBM]
    have h2 : bR ^ 2 / mR ≤ 4 * (1 / (10000 * q)) ^ 2 * ℓ := by
      rw [div_le_iff₀ hM0]; nlinarith
    have h3 : 4500 * (q : ℝ) ^ 2 * (bR ^ 2 / mR) * ((h : ℝ) * u)
        ≤ 4500 * (q : ℝ) ^ 2 * (4 * (1 / (10000 * q)) ^ 2 * ℓ) * 2 := by
      have h4 : 0 ≤ bR ^ 2 / mR := by positivity
      have h5 : 0 ≤ (h : ℝ) * u := by positivity
      have := mul_le_mul h2 hh2 h5 (by positivity)
      have h6 : 0 ≤ 4500 * (q : ℝ) ^ 2 := by positivity
      have h7 := mul_le_mul_of_nonneg_left this h6
      linarith
    have e2 : 4500 * (q : ℝ) ^ 2 * (4 * (1 / (10000 * q)) ^ 2 * ℓ) * 2 = 0.00036 * ℓ := by
      field_simp; ring
    have hℓ0 : 0 ≤ ℓ := le_trans (by positivity) hℓ
    linarith
  have hqa := qavoidQ_mem (mq := mq) hA hψ0 hψ1 h k
  have hsq : 1 / 4 ≤ (1 - qavoidQ n q J mq dJ ψ1 h k) ^ 2 := by
    have h12 : (1 : ℝ) / 2 ≤ 1 - qavoidQ n q J mq dJ ψ1 h k := by linarith
    calc (1 : ℝ) / 4 = (1 / 2) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h12 2
  have hav := (avoidQ_mem (n := n) (q := q) (J := J) (H := h) (d := fun _ => dJ) (fun _ => hA) h k)
  have hfinal : 1 / 4 * exp (-(0.004 * ℓ)) ≤ 1 - avoidQ (n := n) (q := q) J h (fun _ => dJ) h k := by
    have h1 : 1 / 4 ≤ exp (0.004 * ℓ) * (1 - avoidQ (n := n) (q := q) J h (fun _ => dJ) h k) := by
      have := mul_le_mul_of_nonneg_right hρpow
        (by linarith [hav.2] : (0 : ℝ) ≤ 1 - avoidQ (n := n) (q := q) J h (fun _ => dJ) h k)
      linarith
    have e : exp (-(0.004 * ℓ)) * exp (0.004 * ℓ) = 1 := by rw [← exp_add]; simp
    have := mul_le_mul_of_nonneg_left h1 (exp_pos (-(0.004 * ℓ))).le
    rw [← mul_assoc, e, one_mul] at this
    linarith
  have hn1024 : (1024 : ℝ) ≤ n := by
    have : (6 : ℝ) ^ 4 ≤ mR ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    norm_num at this
    linarith
  exact (quarter_exp_ge hn1024).trans hfinal

end ReportFacts.QSample

# Lean 4 checks of `report/report.tex` (December 2026)

Lean `v4.36.0`, Mathlib tag `v4.36.0`. Build:

From the repository root:

```bash
cd lean
lake exe cache get   # first time only: downloads the Mathlib build (about 450 MB)
lake build
```

`lake build` finishes with no errors and no `sorry`. Every theorem below depends only on Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). You can check this with `#print axioms`.

## Verified report statements

### Theorem 2.3 (`thm:lower`) for the 2-Choices model

`TwoChoices.lean` defines the synchronous 2-Choices chain: `n` agents, opinions in `Fin n`, each agent samples an
ordered pair of agents uniformly with replacement, and adopts the common opinion if the two samples agree. The law
of the whole trajectory is built with Mathlib's Ionescu-Tulcea construction (`Kernel.traj`).

| Report location | Statement | Lean theorem |
|---|---|---|
| Theorem 2.3 (`thm:lower`), explicit `δ` form | for `c, δ > 0` there are `η > 0` and `n₀` such that for `n ≥ n₀`, `log n ≤ J ≤ n`, `H ≤ c·n/log n`, every start and every set of opinions with at most `η log n` initial holders each: `ℙ(one of them reaches J holders within H rounds) ≤ n^{1-π²/(4c)+π² log n/(4c²J)+δ}` | `ReportFacts.lower_bound_twoChoices` (`TwoChoices.lean`) |
| Theorem 2.3 (`thm:lower`), "in particular" | same, with `J = n`, all opinions: `ℙ(consensus within H rounds) ≤ n^{1-π²/(4c)+π² log n/(4c²n)+δ}` | `ReportFacts.consensus_slow_twoChoices` |
| Lemma 2.1 (`lem:comparison`) for the model | `𝔼[φ(N_i(t+1)) ∣ 𝓕_t] ≤ φ(N_i(t))·e^{s/n}`, with `φ(j) = ∏_{r=k}^{j-1}(1+s/r²)` | `TwoChoices.chain_phi_step`; one round: `TwoChoices.step_phi_le` |

The "in particular" consequence `ℙ(T ≤ c·n/log n) → 0` for `c < π²/4` follows from the second row by choosing
`δ < π²/(4c) - 1`. The limit itself and the `o(1)` form with `o(log n)` initial sizes are not stated in Lean.

### Probabilistic lemmas for general processes

| Report location | Statement | Lean theorem |
|---|---|---|
| Lemma 2.2 (`lem:laplace`) in full | for independent `E_j ~ Exp(1)` and `S_{k,J} = ∑_{j=k}^{J-1} E_j/j²`: `𝔼[e^{-sS_{k,J}}] = ∏(1+s/j²)⁻¹ ≤ exp[-π√s + k·log(1+s/k²) + 2k + s/J]` | `ReportFacts.laplace`, `clock_transform` (`ClockTransform.lean`) |
| **Lemma 2.4 (`lem:shortclock`)** | for `c, δ > 0` there is `n₀` such that for `n ≥ n₀`, independent `E_j ~ Exp(1)` and every `J`: `ℙ(S_{1,J} ≤ c/log n) ≥ n^{-π²/(4c)-δ}` | `ReportFacts.short_clock` (`ShortClockLower.lean`) |
| Proof of Lemma 2.4 (`lem:shortclock`) | tilted moments: `∫(S-m)²e^{-sS} = V·𝔼[e^{-sS}]` with `m = ∑1/(j²+s)`, `V = ∑1/(j²+s)²`; Chebyshev and change of measure: `ℙ(|S-m| < r) ≥ e^{s(m-r)}·𝔼[e^{-sS}]·(1-V/r²)` | `ReportFacts.clock_tilt_variance`, `clock_window` (`ClockTilt.lean`) |
| same | `π/(2√s) - 1/s - 1/M ≤ ∑_{j<M} 1/(j²+s) ≤ π/(2√s)` and `∑1/(j²+s)² ≤ (1/s)∑1/(j²+s)` | `ReportFacts.sum_f_ge`, `sum_f_le`, `sum_f2_le` (`TiltedMean.lean`) |
| **Lemma A.1 (`lem:bernstein`)** (quoted in the report from Shimizu–Shiraga, proved here) | `X_0 = 0`, adapted, increments bounded above, conditional moment generating bound `𝔼[e^{λΔX} ∣ 𝓕_t] ≤ exp(V·λ²/(2(1-λM/3)))` on `{t < τ}` for `0 ≤ λ < 3/M`: `ℙ(X_t ≥ v for some t ≤ H ∧ τ) ≤ exp(-v²/(2(HV+Mv/3)))` | `ReportFacts.bernstein_maximal_stopped`, `bernstein_maximal` (`Bernstein.lean`) |
| same, the terms | a sum of independent terms (product measure) with `|ξ_i| ≤ M`, mean `0`, `∑𝔼ξ_i² ≤ V` has that moment generating bound; `eˣ ≤ 1 + x + x²/(2(1-|x|/3))` for `|x| < 3` | `ReportFacts.bernstein_mgf_pi`, `bernstein_mgf`, `exp_le_bernstein` |
| **Lemma 3.2 (`lem:witness`)** (for the 2-Choices chain of `TwoChoices.lean`) | `d_t ≤ n`, `(J-1)² ≤ n·d_t`, `1 ≤ J ≤ n`, `k_i ≤ N_i(0)`: `ℙ(N_i(t) < J for all i and D_t ≤ d_t, for all t ≤ H) ≤ ∏_i(1-p_i) ≤ e^{-∑p_i}`, with `1-p_i` the probability that the chain with kernels `𝒦_t` started at `k_i` does not reach `J` within `H` steps | `ReportFacts.TwoChoices.witness`, `witness_exp` (`Witness.lean`) |
| same, one round | one round of the chain: `𝔼∏_{i∈I} g(N_i(t+1)) ≤ ∏_{i∈I} (𝒦_t g)(N_i(t))` for `g` decreasing with values in `[0,1]`, all sizes `< J`, `D_t ≤ d_t`; a sum of independent categorical labels is dominated by independent Bernoulli counts | `ReportFacts.TwoChoices.step_prod_le` (`WitnessStep.lean`), `ReportFacts.categorical_le_bernoulli` (`BernoulliSum.lean`) |
| **Mean bound (9) (`eq:collision-mean`)** (for the 2-Choices chain) | for every `J` and `t`: `𝔼[D_t·𝟙{t < T_J}] ≤ e^{3Jt/n}·D_0` | `ReportFacts.TwoChoices.collision_mean` (`Collision.lean`) |
| same, one round | if all groups are below `J`: `𝔼[D'] ≤ ((1+J/n)² + 2/n)·D ≤ e^{3J/n}·D`, from `𝔼∑_k N_k'² = ∑_k m_k² + ∑_v(1 - ∑_k p_{v,k}²)` | `ReportFacts.TwoChoices.step_collision_le` |
| **The trajectories** (Appendix A, paragraph "The trajectories") | for solutions `y_i` of `y_i' = y_i·(y_i - D̄)/n` on `[0,H]`: initial order is preserved; nonnegativity is preserved; mass `n` is preserved; with mass `n`, nonnegative starts and all trajectories `≤ b` on `[0,T]`: `y_i(t) ≤ y_i(0)·e^{bt/n}` | `ReportFacts.Centers.centers_mono`, `centers_nonneg`, `centers_mass`, `centers_growth` (`Centers.lean`) |
| same, one round | on `[t,t+1]` with all trajectories in `[0,b]` and mass `n`: `|y_i(t+1) - y_i(t) - y_i(t)(y_i(t) - D̄_t)/n| ≤ 5b³/n²` | `ReportFacts.Centers.centers_step` |
| **Lemma 3.1 (`lem:energy`, Tracking)** | for `K, C ≥ 1` there is `n₀` such that for `n ≥ n₀`, `H ≤ C·n/log n` and trajectories on `[0,H]` below `K·log n` starting at the initial counts: `ℙ(|D_t - D̄_t| > log^{3/4} n for some t ≤ H, t < T_{J'}) ≤ 16C(K+2)³·log²n/n`, `J' = ⌈(K+1)log n⌉` | `ReportFacts.TwoChoices.tracking_asymptotic` (`Energy.lean`) |
| same, explicit form | with `B ≥ J'`, `4B/n ≤ 1`, `G = 1+14B/n`: the bound `H·(4B/n)²·B` for the threshold `(8B·G^H)^{1/2}` | `ReportFacts.TwoChoices.tracking` |
| Proof of Lemma 3.8 (`lem:supportincrement`) | the `8/17` count: sizes `< m+b`, `D ≥ m-8b` ⇒ groups of size `≥ m-16b` hold `≥ 8n/17` agents; `(m-b)² - (m+b)(m-8b) = 5mb + 9b²`; `ψ₁²/ψ₀ + (1-ψ₁)²/(1-ψ₀) = 1 + (ψ₁-ψ₀)²/(ψ₀(1-ψ₀))`; Cauchy–Schwarz `P(A) ≥ Q(A)²/𝔼_P[(dQ/dP)²]` | `ReportFacts.many_near_top`, `drift_identity`, `second_moment_factor`, `prob_ge_of_change` (`CompletionFacts.lean`) |
| Proof of Lemma 3.8 (`lem:supportincrement`), the change of measure | for independent Bernoulli trials `𝔼_P[(dQ/dP)²] = ∏(1+(ψ₁-ψ₀)²/(ψ₀(1-ψ₀)))`; `P(𝒜) ≥ Q(𝒜)²·exp(-N e²/v)`; with the report's numbers (`N ≤ 2n²/m`, `(0.9m/n)² ≤ ψ₀ ≤ ½`, `|ψ₁-ψ₀| ≤ 80mb/n²`, `Q(𝒜) ≥ ½`, `b² ≤ 4α²m·log n`, `α = 10⁻⁴`) `P(𝒜) ≥ ¼e^{-0.004 log n} ≥ n^{-1/4}` for `n ≥ 1024` | `ReportFacts.bernoulli_second_moment`, `change_of_measure_lower`, `supportincrement_change`, `quarter_exp_ge` (`ChangeOfMeasure.lean`) |
| Proof of Lemma 3.8 (`lem:supportincrement`), the drifts and the final count | `(m-b)² - J(m-8b) - J(m-b)²/n ≥ 4mb`; `(1-J/n)(m+20b)² - J² ≥ 30mb`; `h·𝔼Δ ≥ 4b`; `2e^{-b²/(100m)} ≤ 2n^{-α²/100}`; at least `8n/(17J)` near-top groups give failure `≤ exp(-8n^{3/4}/(17J))` | `ReportFacts.drift_low`, `drift_tilted`, `exit_by`, `tail_exponent`, `witness_failure` (`SupportFacts.lean`) |
| Appendix B (`sec:moments`) | if `ℙ_c(T > H) ≤ β` for every start, then `ℙ_c(T > rH) ≤ β^r` (Markov property at `H`), `∑_{t<N} ℙ_c(T > t) ≤ H/(1-β)` and `𝔼_c[T] ≤ H/(1-β)`; `T` is the first hitting time of a set | `ReportFacts.TwoChoices.geometric_tail`, `tail_sum_le`, `mean_le`, `hitTime_eq` (`Moments.lean`) |
| Proof of Lemma 3.9 (`lem:largecenter`), the noise of the chosen count | `𝔼[F(C_t,C_{t+1}) | 𝓕_t] = ∫F(C_t, update(C_t,σ))dσ`; one round of a group count satisfies Bernstein's moment generating bound with variance `∑_v p_{v,i}(1-p_{v,i}) ≤ (x·D + x²)/n`; so, stopped at `τ`, `ℙ(Z_t ≥ v for some t ≤ H∧τ) ≤ exp(-v²/(2(HV + v/3)))` for both signs | `ReportFacts.TwoChoices.chain_condExp_pair`, `mgf_step`, `gvar_le`, `group_noise` (`GroupNoise.lean`) |
| Proof of Lemma 3.9 (`lem:largecenter`), the Gronwall step | `X(X-D) - y(y-D̄) = (X+y-D)(X-y) - y(D-D̄)`; discrete Gronwall `a_r ≤ A + κ∑_{v<r}a_v ⇒ a_r ≤ A(1+κ)^r`; with the count and trajectory recursions, tracking `|D-D̄| ≤ w`, `|X+y-D| ≤ 2b`, `|y| ≤ b`, `X_0 = y_0` and `|Z| ≤ ζ`: `|X_r - y_r| ≤ (ζ + R(bw/n + ε))(1+2b/n)^r` | `ReportFacts.drift_identity_center`, `discrete_gronwall`, `largecenter_pathwise` (`LargeCenterPath.lean`) |
| Lemma 3.9 (`lem:largecenter`), explicit form (the hit of `J`; Lemma 3.7 (`lem:largefinish`) then finishes via `largefinish_restart`) | trajectories `y` solving (5) (`eq:centers`) on `[0,H]` from the start, in `[0,b]`, with `D̄ + w ≤ b`, `w = √(8bG^H)`, `J ≤ b`, `4b/n ≤ 1`, `25b⁴ ≤ n²`; if `(ζ + H(bw/n + 5b³/n²))(1+2b/n)^H < y_{i₀}(H) - J`, then `ℙ(T_J > H) ≤ H(4b/n)²b + 2exp(-ζ²/(2(2Hb²/n + ζ/3)))` | `ReportFacts.TwoChoices.largecenter_hit` (`LargeCenter.lean`) |
| Lemma 3.9 (`lem:largecenter`), asymptotic form | for `L, C ≥ 1` there is `n₀` such that for `n ≥ n₀`, `1 ≤ H ≤ Cn/log n`, trajectories from the start with `y ≤ 3L log n` and `y_{i₀}(H) ≥ 3L log n - 1`: `ℙ(no size reaches ⌈2L log n⌉ by H) ≤ 16C(3L+2)³ log²n/n + 2n^{-δ²/(2(2Cβ²+δ/3))}`, `β = 3L+2`, `δ = L/(4e^{2βC})` | `ReportFacts.TwoChoices.largecenter_asymptotic` (`LargeCenter.lean`) |
| Existence of the trajectories, (5) (`eq:centers`) | for `n > 0`, `H ≥ 0` and a start `y⁰ ≥ 0` with `∑ y⁰ = n` there are trajectories on `[0,H]` from `y⁰`, staying in `[0,n]` (Picard–Lindelöf for the clamped field, then a comparison argument shows the clamp never acts) | `ReportFacts.Centers.centers_exist`, `centers_exist_mem` (`CentersExist.lean`) |
| Lemma 3.8 (`lem:supportincrement`), drift phase | one round: `E[e^{-λ(N'-N)}] ≤ (1-(m̲/n)²+(m̲/n)²e^{-λ})^{n-J}(1-d/n+(d/n)e^{λ})^J` when `m̲ ≤ N ≤ J`, `D ≤ d` (and the upper-tail version); gated exponential supermartingale maximal bound; on the chain, if that bound is `≤ e^K`, `K ≤ 0`: `ℙ(∀ t ≤ h, D_t ≤ d ∧ N_t < J) ≤ e^{-λ(N_0-m̲+1)} + e^{λ(J-1-N_0)+hK}` | `ReportFacts.TwoChoices.support_mgf_step`, `support_mgf_step_up`, `ReportFacts.exp_gated_maximal`, `ReportFacts.TwoChoices.support_hit` (`SupportStep.lean`) |
| Lemma 3.8 (`lem:supportincrement`, `α = 10⁻⁴`) and Lemma 3.7 (`lem:largefinish`), first claim, without the supportincrement hypothesis | with `log n ≥ 10⁹`, `log n ≤ m < A`, `2A⁴ ≤ n`: `ℙ(no group reaches m + ⌈α√(m log n)⌉ within 2⌈n/m⌉ rounds) ≤ 3n^{-α²/100}`; the size conditions hold for `n ≥ n₀(C₂)` when `A ≤ C₂ log²n + 1`. Proof: drift phase (`λ = b/(2m)`), restart at high `D`, tilted witness chain with a per-trial Cauchy–Schwarz (no Bernstein coupling). `largefinish_first_proved` keeps only `thm:completion` as a hypothesis | `ReportFacts.TwoChoices.supportincrement_explicit`, `supportincrement`, `supportincrement_asymptotic`, `largefinish_first_proved`, `ReportFacts.supportincrement_threshold` (`SupportIncrement.lean`) |
| Lemma 3.3 (`lem:tilt`, Growth of the excess) | for `K ≥ 1`, `C₁ ≥ 0`, `U > π²/4`, `ρ > π²/(4U)` there is `n₀` such that for trajectories below `K log n` on `[0,H]`, `H = ⌊Un/log n⌋`, `1 ≤ j₀ < J ≤ K log n`, `D̄ ≤ y_{i₀} + C₁`: the scalar chain with schedule `D̄_t + log^{3/4} n` reaches `J` within `H` steps with probability `≥ n^{-ρ}`. Discrete-time proof: one-round split into excess, bulk and kill with a merge error, a subsolution by backward induction, and `short_clock` for the excess | `ReportFacts.Tilt.tilt` (`Tilt.lean`), `tilt_explicit` (`TiltExplicit.lean`), helpers in `TiltBexp`, `TiltExcess`, `TiltSplit`, `TiltBulk`, `TiltStep`, `TiltAsymp` |
| Lemma 3.4 (`lem:survival`) | no separate Lean statement. The Lean proof of Lemma 3.3 works in discrete time and bounds the killing inside one backward induction over the rounds. Jensen's inequality prices the kill in each round of the bulk | `ReportFacts.Tilt.bulk_round`, `bulk_real` (`TiltBulk.lean`), used by `Tilt.tilt` |
| Lemma 3.5 (`lem:trials`) | (i) `j₀ ≥ 1` exists and some group has exactly `j₀` holders. (ii) `D̄_t ≤ y_{i₀}(t) + b·e^{bH/n}·m/n` for trajectories at most `b` on `[0,H]`, where `m < n/log n` counts the agents in groups above `j₀`. (iii) the groups with at least `j₀` holders number at least their total size divided by the largest size | `ReportFacts.Main.quantile_spec`, `dbar_le_trials`, `card_ge` (`MainAux1.lean`), used in `trials_at` (`MainAux3.lean`) |
| **Theorem 3.6 (`thm:completion`)** (D'Archivio; the report quotes it, proved here) | there is `C₀ > 0` such that for `n ≥ n₀` and every start with `M ≥ C₀ log²n`: `ℙ(no consensus by C₀ n log n/M) ≤ n^{-2}`. Proof: D'Archivio's balancing phase, then stages in which `D` grows by `1%` within `O(n log n/D)` rounds (weak opinions vanish, a near-tie between two strong opinions breaks, `D` does not drop) | `ReportFacts.CompletionProof.completion_proved` (`Completion/Final.lean`); statement `ReportFacts.Main.Completion` (`MainAux2.lean`); parts in `Completion/*.lean` |
| Theorem 1.1 (`thm:main`), Corollaries 4.1 (`cor:seed`) and 4.2 (`cor:diversity`) and the moments, with no hypothesis | the conditional theorems below applied to `completion_proved` | `ReportFacts.Main.thm_main_proved`, `thm_main_distinct_proved`, `cor_seed_time_proved`, `cor_seed_wins_proved`, `cor_seed_loses_proved`, `diversity_unconditional`, `diversity_tendsto_proved` (the report's limit form), `thm_main_moments_proved`, `cor_seed_moments_proved` (`Unconditional.lean`) |
| Theorem 1.1 (`thm:main`), explicit form, assuming only Theorem 3.6 | for every `ε > 0` there are `c, η > 0` and `n₀`: from every start `ℙ(T > (π²/4+ε)n/log n) ≤ n^{-c}` and `𝔼T ≤ (π²/4+ε)n/log n`; from every start with all groups `≤ η log n` (in particular all-distinct) `ℙ(T ≤ (π²/4−ε)n/log n) ≤ n^{-c}` and `𝔼T ≥ (π²/4−ε)n/log n`. Higher moments are not formalized | `ReportFacts.Main.thm_main`, `thm_main_distinct` (`Main.lean`), glue in `MainAux1`–`MainAux9` |
| Corollary 4.1 (`cor:seed`), explicit form, assuming only Theorem 3.6 | seed of size `λ log n ± θ log n`, others `≤ η log n`: `T` within `(min(π²/4, 1/λ) ± ε)n/log n` except with probability `n^{-c}`; the seed wins w.h.p. if `λ > 4/π²` and loses w.h.p. if `λ < 4/π²` | `ReportFacts.Main.cor_seed_time`, `cor_seed_wins`, `cor_seed_loses` (`Main.lean`) |
| Corollary 4.2 (`cor:diversity`) | for `ε ∈ (0,1)` there is `R` such that for every `κ > 0`, from starts with groups `≤ η log n`: except with probability `κ`, at time `⌊(1−ε)T⌋` the number of opinions is within factor `1−κ` of the start and every group has `< R log n + 1` holders; also the `o(log n)` limit form. `diversity_proved` assumes only Theorem 3.6 | `ReportFacts.diversity`, `diversity_tendsto` (`Diversity.lean`), `ReportFacts.diversity_proved` (`DiversityMain.lean`) |
| Theorem 1.1 (`thm:main`) and Corollary 4.1 (`cor:seed`), every fixed positive moment | for real `p > 0` and `ε > 0`, for large `n`: `𝔼T^p ≤ ((π²/4+ε)n/log n)^p` from every start, `𝔼T^p ≥ ((π²/4−ε)n/log n)^p` from starts with groups `≤ η log n`; for the seed, both bounds with `min(π²/4, 1/λ) ± ε`. Proof by restart blocks with geometric tails, not uniform integrability | `ReportFacts.Main.thm_main_moments`, `cor_seed_moments` (`MainMoments.lean`) |
| Proposition 4.3 (`prop:qlower`) on the `q`-sample chain | model: adopt if all `q` samples (with replacement) agree; for `q ≥ 2`, `c, δ > 0` there is `η`: from starts with groups `≤ η log n`, `ℙ(T ≤ c(n/log n)^{q-1}) ≤ n^{1-(𝒞_q/c)^{1/(q-1)}+δ}`; and the limit form for `c < 𝒞_q` with `o(log n)` groups | `ReportFacts.qlower_explicit`, `qlower`, model `ReportFacts.QSample.chain` (`QLowerChain.lean`) |
| **Theorem 4.4 (`thm:qupper`)** (the report gives a sketch, proved here) | for `q ≥ 3` and `ε > 0` there are `c > 0` and `n₀` such that for `n ≥ n₀` and every start of the `q`-sample chain: `ℙ(no consensus at any time k ≤ (𝒞_q+ε)(n/log n)^{q-1}) ≤ n^{-c}`. The convergence claim follows together with `qlower` | `ReportFacts.QSample.upper_uniform_q` (`QUpper/UpperQ.lean`), parts in `QUpper/*.lean` |
| Theorem 2.3 (`thm:lower`), `o(1)` and limit forms | for sequences of starts with `o(log n)` groups, targets `log n ≤ J ≤ n`, horizons `H ≤ c·n/log n`: for every `δ > 0`, eventually `ℙ(some group reaches J by H) ≤ n^{1-π²/(4c)+π² log n/(4c²J)+δ}`; and `ℙ(T ≤ c·n/log n) → 0` for every `c < π²/4` | `ReportFacts.lower_bound_littleO`, `lower_tendsto` (`LowerLimit.lean`) |
| Lemma 2.4 (`lem:shortclock`) for the full clock `S = ∑_{j≥1} E_j/j²` | `S` converges a.s. (finite mean); for `c, δ > 0` and large `n`: `ℙ(S ≤ c/log n) ≥ n^{-π²/(4c)-δ}`, and the same for every `S_{1,J}`; an i.i.d. `Exp(1)` family exists. Proof: the finite tilt on `S_{1,M}` at `c' < c` plus Markov on the tail, not a tilt of `S` itself | `ReportFacts.short_clock_full`, `fullClock_summable_ae`, `clock_le_fullClock_ae`, `exists_fullClock` (`ShortClockFull.lean`) |
| Remark after Proposition 4.3 (`prop:qlower`) | `7.065 ≤ 𝒞_3 < 7.075` and `41.05 ≤ 𝒞_4 < 41.15`, so `𝒞_3 ≈ 7.07` and `𝒞_4 ≈ 41.1` as the report rounds them | `ReportFacts.C_three_approx`, `C_four_approx` (`ConstantsNumeric.lean`) |
| Proof of Lemma 3.7 (`lem:largefinish`) | `1/√m - 1/√m' ≥ b/(4m^{3/2})`; the stage costs `4n/m_j` sum to at most `16n/(α√(M·log n))` | `ReportFacts.stage_telescope`, `stages_sum` |
| Restarts ("restart Lemma X at that hit") in the proofs of Lemmas 3.7 (`lem:largefinish`) and 3.9 (`lem:largecenter`) | Markov property: from any history up to `s`, `k ↦ C_{s+k}` has law `chain(C_s)`; `ℙ(A ∩ {shifted path ∈ B}) = ∫_A ℙ_{C_s}(B)`; strong Markov: if `ℙ_c(B) ≤ δ` for all `c ∈ S`, then `ℙ(τ ≤ H, C_τ ∈ S, path after τ ∈ B) ≤ δ` | `ReportFacts.TwoChoices.traj_map_shift`, `markov_set`, `strong_markov_le` (`Markov.lean`) |
| Lemma 3.7 (`lem:largefinish`), second claim | if every start with a group of at least `x` holders reaches consensus within `h` rounds except with probability `δ`, and `x ≤ J`, then from any start `ℙ(T > H + h) ≤ ℙ(T_J > H) + δ` (integer times) | `ReportFacts.TwoChoices.largefinish_restart`; general form `restart_le` (`Restart.lean`) |
| Lemma 3.7 (`lem:largefinish`), first claim (its proof in Appendix A, `app:proofs`) | with Lemma 3.8 (uniform over starts, failure `δ`) and Theorem 3.6 (failure `δ_c` within `h` rounds) as hypotheses: from a largest group `M ≥ log n`, consensus within `R + h` rounds except with probability `K·δ + δ_c`, where `K ≤ A` and `R ≤ 16n/(α√(M log n))` | `ReportFacts.TwoChoices.largefinish_first`; stage induction `stages_le` (`LargeFinish.lean`) |
| Proof of Lemma 3.1 (`lem:energy`), drift | `1 + 𝔼[Ψ̃_{t+1} ∣ 𝓕_t] ≤ (1 + 14B/n)(1 + Ψ_t)` (the report's `G`); `|f(x)-f(y)| ≤ 4B|x-y|`, `n|D_x - D_y| ≤ 2(Bn)^{1/2}|x-y|` | `ReportFacts.TwoChoices.energy_drift`, `ReportFacts.f_lip`, `dbar_lip` (`EnergyDrift.lean`) |
| Proof of Lemma 3.1 (`lem:energy`), noise | `Var(Ψ̃_{t+1} ∣ 𝓕_t) ≤ (4B/n)²·D_t` by Efron–Stein; `𝔼ξ_H² ≤ H(4B/n)²B`; Doob: `ℙ(max_{t≤H} ξ_t² ≥ 1) ≤ 𝔼ξ_H²` | `ReportFacts.TwoChoices.variance_clipE` (`EnergyStep.lean`), `ReportFacts.efron_stein` (`EfronStein.lean`), `integral_xi_sq_le`, `xi_maximal` |
| Proof overview in Section 1 (`sec:overview`), Chernoff step | `ℙ(S_{k,J} ≤ u) ≤ e^{su}·𝔼[e^{-sS_{k,J}}]` | `ReportFacts.clock_chernoff` |
| Lemma 2.1 (`lem:comparison`) | for any adapted `N_t ≤ n` with `N_0 = k` a.s. and the one-step `φ` bound: `ℙ(N_t ≥ J for some t ≤ H) ≤ e^{sH/n}·∏_{r=k}^{J-1}(1+s/r²)⁻¹`; the union over a set of opinions | `ReportFacts.growth_bound_of_phi`, `growth_bound_union` (`Comparison.lean`) |
| same, with the report's hypothesis | gains stochastically below `Bin(n-j,(j/n)²)` imply the `φ` bound | `ReportFacts.growth_bound`, `phi_step_of_growth` |
| Proof of Lemma 2.1 (`lem:comparison`) | `𝔼[x^Γ] = (1-p+px)^m` for `Γ ~ Bin(m,p)`, and `(1+(j/n)²·s/j²)^{n-j} ≤ e^{s/n}` | `ReportFacts.integral_pow_binomial`, `comparison_step` (`BinomialPGF.lean`) |
| same (optional stopping) | for a nonnegative supermartingale: `ε·ℙ(max_{k≤n} X_k ≥ ε) ≤ 𝔼[X_0]` | `ReportFacts.supermartingale_maximal` (`Supermartingale.lean`) |
| Theorem 2.3 (`thm:lower`) for any process with the growth property | as in the first table | `ReportFacts.lower_bound` (`LowerBound.lean`) |

### Deterministic facts

| Report location | Statement | Lean theorem |
|---|---|---|
| Proposition 4.3 (`prop:qlower`), remark after it | `𝒞_2 = π²/4` for `𝒞_q := (q-1)^{q-1}·(π/(q·sin(π/q)))^q` | `ReportFacts.C_two` (`Constants.lean`) |
| same | `𝒞_3 = 32π³/(81√3)` | `ReportFacts.C_three` |
| same | `𝒞_4 = 27π⁴/64` | `ReportFacts.C_four` |
| Proof of Proposition 4.3 (`prop:qlower`) | `I_q = ∫₀^∞ dy/(1+y^q) = π/(q·sin(π/q))` for real `q > 1` (and natural `q ≥ 2`) | `ReportFacts.beta_integral`, `beta_integral_nat` (`Beta.lean`) |
| same | `𝒞_q = (q-1)^{q-1}·I_q^q` | `ReportFacts.C_eq_beta` |
| same | `∫₀^∞ log(1+s/x^q) dx = q·I_q·s^{1/q}` for real `q > 1` | `ReportFacts.integral_log_one_add_div_rpow` (`GeneralQ.lean`) |
| same | for `q ≥ 2`, `1 ≤ k < n`: `∏_{r=k}^{n-1}(1+s/r^q)⁻¹ ≤ exp[-q·I_q·s^{1/q} + k·log(1+s/k^q) + qk + s/n^{q-1}]` | `ReportFacts.qlaplace_prod` (`QLower.lean`) |
| same | the optimized exponent is `-(𝒞_q/c)^{1/(q-1)}·log n` | `ReportFacts.qlower_exponent` |
| Proof overview in Section 1; proofs of Lemmas 2.2 (`lem:laplace`) and 2.4 (`lem:shortclock`) | `∫₀^∞ log(1+s/x²) dx = π√s` for `s > 0` | `ReportFacts.integral_log_one_add_div_sq` (`LogIntegral.lean`) |
| Lemma 2.2 (`lem:laplace`) and its proof | for `1 ≤ k < J`, `s > 0`: `∏_{j=k}^{J-1}(1+s/j²)⁻¹ ≤ exp[-π√s + k·log(1+s/k²) + 2k + s/J]` | `ReportFacts.laplace_prod` (`Laplace.lean`); sum form `laplace_sum` |
| Proof of Lemma 2.4 (`lem:shortclock`), first display | `∑_{j≥1} log(1+s/j²)` converges and is `≤ π√s` | `ReportFacts.tsum_g_le` (`ShortClock.lean`); partial sums `sum_g_le` |
| Proof overview in Section 1 (`sec:overview`) | `s·u - π√s ≥ -π²/(4u)`, with equality at `√s = π/(2u)` | `ReportFacts.chernoff_exponent_ge`, `chernoff_exponent_min` |
| Proof of Lemma 2.4 (`lem:shortclock`) | with `√s = π log n/(2c')`: `-π√s + s·(2c'-c)/log n = -π²c·log n/(4c'²)` | `ReportFacts.tilt_exponent` |

## What is not verified

- **Uniqueness of the trajectories.** Existence is proved (`CentersExist.lean`); uniqueness is not needed and not proved.

## How the proofs differ from the report

- Theorem 3.6 (`thm:completion`) is proved directly for 2-Choices and does not follow Shimizu–Shiraga's Theorem 2.1, which
  D'Archivio cites. After D'Archivio's balancing phase, each stage keeps `D` within `1%` of a fixed `x`, so the
  thresholds for weak and strong opinions are fixed numbers. A tangent-line bound on `D` replaces negative
  association. Ties between two strong opinions break by an escape-then-growth argument on their difference
  (`PairEscape`, `PairGrow`, `PairBreak`). The constants are large and not optimized.

- `LogIntegral.lean` writes the antiderivative `x·log(1+s/x²) + 2√s·arctan(x/√s)` as
  `x·log(x²+s) - 2·x·log x + 2√s·arctan(x/√s)`. The two forms are equal for `x > 0`, and the second is continuous at `0`.
  Mathlib's `integral_Ioi_of_hasDerivAt_of_nonneg` then gives the integral without a separate integrability argument.
- `Laplace.lean` uses the bound `∑ g(j) ≥ ∫_k^J g` (`AntitoneOn.integral_le_sum_Ico`) and the fundamental theorem of
  calculus on `[k, J]`, as the report does. The two missing integrals are bounded through the antiderivative:
  at zero by `arctan y ≤ y`, and at infinity by showing that `F(x) + s/x` decreases toward `π√s`.
  The report writes the second bound as `∫_J^∞ g ≤ s/J`.
- `Beta.lean` derives `∫₀^∞ u^{a-1}/(1+u) du = Γ(a)Γ(1-a)` (not in Mathlib) by writing `1/(1+u)` as a Gamma
  integral and applying Tonelli, then uses Mathlib's reflection formula `Real.Gamma_mul_Gamma_one_sub` and the
  substitution `u = y^q` (`integral_comp_rpow_Ioi`). The report calls this step "the beta integral".
- `Comparison.lean` proves Lemma 2.1 through the supermartingale `φ(N_t)·e^{-st/n}` and the
  maximal inequality, as the report does. The main theorem `growth_bound_of_phi` assumes the one-step `φ` bound
  directly, so it does not need the full conditional law of the gains.
- `TwoChoices.lean` bounds `φ(N')` by `φ(j)·(1+s/j²)^Γ`, where `Γ` counts the agents outside the group whose two
  samples both hold it. It ignores losses, as the report does. `(1+s/j²)^Γ` is a product of independent factors, one
  per agent, so its mean is `(1+(j/n)²·s/j²)^{n-j}`. The exact binomial law of `Γ` is not needed.
- `ShortClockLower.lean` follows the report's tilt, with `√s = π log n/(2c')`, but never defines the tilted law `ℚ`.
  Its mean and variance are the first two derivatives of the cumulant function `log 𝔼[e^{tS}]` (Mathlib's
  `deriv_cgf`, `iteratedDeriv_two_cgf_eq_integral`). Chebyshev and the change of measure are one inequality between
  integrals against `e^{-sS} dℙ` (`clock_window`). The window is `|S - m| < (c-c')/log n` around the tilted mean `m`
  itself. The clock is the finite `S_{1,M}`, with `M ≥ max(J, s)`, and `S_{1,J} ≤ S_{1,M}`.
- `Witness.lean` defines `1-p_i` by the backward recursion `avoid` (the probability, under the kernels `𝒦_t`, of
  not reaching `J` in the remaining steps) instead of naming the kernel chain. The kernel drops the `min{J, ·}`:
  `avoid` is `0` at and above `J`, which is the same. The event is written as "all sizes stay below `J` and
  `D_t ≤ d_t` for every `t ≤ H`", which equals the report's event `{T_J > H, D_t ≤ d_t for t ≤ H, t < T_J}`.
  The report's `d_t < n` is weakened to `d_t ≤ n`, and Lean adds `1 ≤ J ≤ n`.
- `Energy.lean` follows the report's proof with three changes. The Lipschitz constant of `f` is `4B`, not `5B`, so
  `G = 1 + 14B/n`. The one-round error of the trajectories is bounded coordinatewise by `5b³/n²` (mean value inequality)
  instead of `5B^{5/2}/(2n²)` in norm. The martingale `ξ` uses the clipped energy at every step and the
  indicator `𝟙{r < T_{J'}}` in place of stopping. `D̄` sums over all opinions; an opinion with `N_i(0) = 0` has
  trajectory `0`, so it adds nothing.
- `Bernstein.lean` proves Bernstein's inequality directly instead of citing Freedman through Shimizu–Shiraga. The
  report's hypothesis ("at most a sum of terms independent given `𝓕_t`") is split in two: `bernstein_maximal`
  assumes the conditional moment generating bound, and `bernstein_mgf_pi` proves that bound for independent terms
  over a product measure. For a Markov chain, the two connect as in `TwoChoices.chain_phi_step`. Lean also assumes
  that the increments are bounded above by some constant, which keeps `e^{λX_t}` integrable. All uses in the
  report have this.
- `ShortClock.lean` proves each step `g(j) ≤ ∫_{j-1}^j g` by the mean value theorem on the antiderivative. This avoids
  integrability of `g` near `0`.

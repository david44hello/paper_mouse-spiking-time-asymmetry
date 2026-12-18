# What to read

This folder formalizes in Lean 4, with Lean's mathematical library Mathlib, Section 2 (Mathematical Framework and Scope of Estimators) of the paper *Action Ignites Mouse Spiking Time Asymmetry While Reversible Controls Reproduce Its Predictive Hierarchy*: selected mathematical results from Propositions 1, 2 and 3(b), the explicit counterexamples that bound their scope, and the pair-law mixture counterexample from the setup. Every theorem uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and no result from outside this formalization is assumed: every hypothesis of a theorem is part of its statement. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps each claim of Section 2 to its Lean theorem, or says why it is not formalized; [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem. The empirical results of the paper (Sections 3–5) are not formalized.

## The setting in Lean

Definitions are in `SpikingTimeAsymmetry/Defs/Basic.lean` and `SpikingTimeAsymmetry/Defs/Examples.lean`; statements in `SpikingTimeAsymmetry/Paper/Statements.lean`.

- A zero-mean stationary vector process is described by its lag-0 covariance `S0 = Σ₀` and its lag-`τ` cross-covariance `St = Σ_τ = E[x_t x_{t+τ}ᵀ]`, square real matrices indexed by any finite type. The pair covariance `Γ_f = [[Σ₀, Σ_τ], [Σ_τᵀ, Σ₀]]` (`gammaF`) is indexed by `n ⊕ n`; the block swap `P` is `swapP`, and `Γ_b = P Γ P` is `gammaB`.
- `pairAsym S0 St` is `𝒜_τ = ½ Tr(Γ_b⁻¹ Γ_f − I)`; `gaussKL S1 S2` is the closed form `½[Tr(S2⁻¹ S1) − dim + log(det S2 / det S1)]`; `lambdaP` and `rotScore` are `Λ_p(τ)` and `𝒬_τ`; `qDrift`, `eprOU` are `Q = ½(AΣ₀ − Σ₀Aᵀ)` and `Φ_OU = Tr(D⁻¹ Q Σ₀⁻¹ Qᵀ)`. The stationary Ornstein–Uhlenbeck process enters through its lag covariance `Σ_τ = Σ₀ exp(τ Aᵀ)` (`ouLagCov`), with `Σ₀ ≻ 0`, `D ≻ 0` and the Lyapunov equation `AΣ₀ + Σ₀Aᵀ = −2D`.
- `mOdd G = (P G P)⁻¹ − G⁻¹` and `cvLLR GA GB = ¼[Tr(M^(A) Γ̂^(B)) + Tr(M^(B) Γ̂^(A))]`. Random fitted covariances are measurable matrix-valued functions on a probability space; expectations are entrywise integrals.
- For two regions `Z = (X, Y)` (index `m ⊕ n`, dimensions may differ), Gaussian conditional covariances are Schur complements (`condCov`); `teGauss` is the one-step predictive information from `X` into `Y`, `deltaT` is `Δ𝒯_{X→Y}`, `iSelf` is `I_self(X)`, `qXY` is `Q_XY(τ)`, and `gammaRev` is `Γ_rev = ½(Γ_f + P Γ_f P)`.
- `fFrac K m α` and `dEff K α` are `f_m(α)` and `D_eff(α)` for `λ_k = k^{-α}`, `k = 1, …, K`.
- The 8-state periodic path, its 3-bin trials and their fitted pair covariances (separate endpoint centering, endpoint-symmetrized marginal, ridge `I/4`) are `cyclePath`, `periodicTrial` and `trialFit`.

## What is proved

Every row below is proved with no hypothesis beyond its statement.

Section 2 setup:

- `Γ_f ≻ 0` implies `Λ_p(τ) ≻ 0` (`setup_lambdaP_posDef`).
- At finite lag `𝒬_τ ≠ 𝒜_τ` in general: for the printed 2D Ornstein–Uhlenbeck process at `τ = 0.5`, `𝒜_{0.5}` and `𝒬_{0.5}` agree with `0.201929` and `0.164575` to within `5·10⁻⁷` (`setup_finite_lag_example`).
- A moment-matched Gaussian divergence does not lower-bound the true pair divergence: for `0 < ε < 1`, the pair law equal to `𝒩(0, Γ_f)` rescaled by `ε^{-1/2}` with probability `ε` and to the zero pair otherwise has second moments `Γ_f`, its time-reversed pair law is the same mixture built from `Γ_b`, and its divergence is `ε 𝒜_τ` (`setup_mixture_counterexample`; stated for the pair law, not for whole trajectories).

Proposition 1:

- (a) The closed form of the Kullback–Leibler divergence between centered nondegenerate Gaussian measures, for Mathlib's `multivariateGaussian` and `klDiv` (`prop_1a_gaussian_klDiv`); `P² = I` and `det Γ_b = det Γ_f` (`prop_1a_det`); Eq. (1) in both trace forms (`prop_1a_trace_form`, `prop_1a_gaussKL`) and as the divergence `KL(𝒩(0, Γ_f) ‖ 𝒩(0, Γ_b)) = 𝒜_τ` (`prop_1a_klDiv`); `𝒜_τ ≥ 0` (`prop_1a_nonneg`), with equality exactly when `Q_τ = 0` (`prop_1a_eq_zero_iff`).
- (b) Under the Lyapunov equation, `A = (−D + Q) Σ₀⁻¹` (`prop_1b_drift`); `Tr(D⁻¹ Q Σ₀⁻¹ Qᵀ) = ‖D^{-1/2} Q Σ₀^{-1/2}‖_F²` (`prop_1b_frobenius`); for the stationary OU lag covariance, `𝒬_τ / τ → Φ_OU` and `𝒜_τ / τ → Φ_OU` as `τ → 0⁺` (`prop_1b_limit_rotScore`, `prop_1b_limit_pairAsym`).
- (c) `M` is `P`-odd and `Tr(M H) = 0` for swap-invariant `H` (`prop_1c_parity`); `E[cv-LLR] = 0` for independent halves with swap-invariant expected fitted estimators and integrable entries (`prop_1c_expectation`); Counterexample (i): exact lag-one reversibility, strictly positive definite fits and exact expected split-half log-likelihood ratio `1/5` (`prop_1c_counterexample_i`); Counterexample (ii): pooled-mean subtraction gives opposite residuals, and two halves sharing one fitted covariance collapse to the plug-in divergence `≥ 0` (`prop_1c_counterexample_ii`).
- (d) Independence of the trajectory arrays with exchangeability of each is sufficient for permutation invariance (`prop_1d_sufficient`); the fair-bits example (probabilities `1`, `1/2`, `3/4`; `prop_1d_bits`); the fixed-time example with `𝒜₁ = 4/3` nats and zero marginal divergences, at covariance level (`prop_1d_pointwise_counterexample`); vanishing cross-neuron lag covariance under the product model (`prop_1d_product_cov`); preservation of each neuron's trial multiset, PSTH and trial-summed products (`prop_1d_pointwise_preserved`).

Proposition 2:

- (a) The sufficient model for probe-`Y` permutation invariance (`prop_2a_sufficient`); additivity of the pair divergence under a product pair law (`prop_2a_additive`).
- (b) `Q_XY(τ) = 0` under detailed balance (`prop_2b_qXY_zero`); antisymmetry of `Δ𝒯` (`prop_2b_deltaT_antisymm`); `Δ𝒯_{1→2} = ½ log(55/58) ≈ −0.02655` nats for the reversible VAR(1) (`prop_2b_reversible_var`); `Γ_rev ≻ 0`, `Q_τ ≡ 0`, preserved lag-zero blocks (`prop_2b_gammaRev`) and preserved symmetric lag blocks, also when `dim X ≠ dim Y` (`prop_2b_gammaRev_blocks`); the 4D example `I_self(X) = −log 0.84 → 0` (`prop_2b_isSelf_example`); the non-decomposition example `Δ𝒯_rev = 0`, `Δ𝒯_obs(M) = Δ𝒯_obs(Mᵀ) = ½ log(55/58)` (`prop_2b_nondecomposition`).

Proposition 3(b):

- `f_m` strictly increases in `α` for `0 < m < K`, for every real `α` (`prop_3b_fFrac_strictMono`); `D_eff` strictly decreases on `α ≥ 0` for `K ≥ 2` (`prop_3b_dEff_strictAntiOn`); `D_eff'(0) = 0` (`prop_3b_dEff_deriv_zero`); `D_eff ≡ 1` for `K = 1` (`prop_3b_dEff_one`); `Φ_OU = ‖B‖_F² / γ` for `D = γΣ₀`, `Q = Σ₀^{1/2} B Σ₀^{1/2}`, with the drift satisfying the Lyapunov equation (`prop_3b_no_universal_law`).

## Not formalized

The mixture counterexample for whole trajectories (it is proved for the pair law `(x_t, x_{t+τ})`, which is what the divergences compare); the remark that vanishing at one lag does not imply process-wide detailed balance; Proposition 3(a), the thermodynamic uncertainty relation, which the paper cites as motivation and does not use; and Proposition 3(c), the cross-spectral characterization and the Ornstein–Uhlenbeck sum rule (Fourier analysis of matrix-valued covariance functions). Outputs of simulations and numerical runs are not mathematical claims and are not counted.

## Where the Lean proofs differ from the printed ones

- Proposition 1(a): the paper quotes the Gaussian Kullback–Leibler formula as standard; here it is proved from Mathlib's Gaussian measures (density of the transported standard Gaussian, the log-likelihood ratio and second moments). Nonnegativity of `𝒜_τ` uses `Tr(Γ_b⁻¹Γ_f) = Tr(Γ_f⁻¹Γ_b)` and the identity `Tr(B⁻¹A) + Tr(A⁻¹B) − 2·dim = vec(A − B)ᵀ (A⁻¹ ⊗ B⁻¹) vec(A − B)`, a positive definite quadratic form.
- Proposition 1(b): the paper quotes the small-lag limits as a known Ornstein–Uhlenbeck formula; here both limits are proved from the first-order expansion of `exp(τAᵀ)`. For `𝒜_τ` the proof writes `𝒜_τ / τ` through the Schur complement `Σ₀ − Σ_τ Σ₀⁻¹ Σ_τᵀ` divided by `τ`, which tends to `2D`.
- Proposition 1(d), the fixed-time example: proved at the level of covariances, with the joint covariance written as `C Cᵀ` in the independent standard normal coordinates `A, B, E, F`.

## How the release was checked

`scripts/check.sh` (see [README.md](README.md)) builds every proof, checks the hashes of the frozen statement files, scans the sources and compares the axioms Lean reports for every theorem in `CLAIM_MAP.tsv` with [AUDIT.md](AUDIT.md). With Lean 4.35.0 the clean build and axiom audit passed for all 37 declarations, each using only `propext`, `Classical.choice` and `Quot.sound`; [PrintAxioms.lean](PrintAxioms.lean) prints the same axiom lists. Lean's `leanchecker` replayed the 13 modules containing declarations. The root module contains only imports. The full export covered all 398 requested names and 58,155 declaration records including dependencies, with none missing or skipped. All seven checker runs accepted the export. These were Lean's `leanchecker` in default and paranoid modes, Lean4Lean, `con-leche` and `con-ron` in verified mode, and NanoDa 0.4.19 and 0.4.32. Both NanoDa runs reported zero type-checking errors and a separate error displaying axioms. We checked the axioms directly with Lean and the export inventory.

Both standard and `--paranoid` runs of `lake comparator` (folder [../comparator](../comparator)) accepted all 37 statements using NanoDa 0.4.32 as described in the comparator README. The comparison checks agreement with the Lean statements. The claim map explains which paper results those statements represent.

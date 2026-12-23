-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Definitions

## Gaussian pair laws and time reversal

Second-order (Gaussian) time-reversal quantities for a zero-mean stationary vector process
`x_t ∈ ℝⁿ` with lag-0 covariance `S0 = E[x_t x_tᵀ]` and lag-`τ` cross-covariance
`St = E[x_t x_{t+τ}ᵀ]`.

* `gammaF S0 St` is the forward pair covariance `Γ_f` of `(x_t, x_{t+τ})`, a block matrix on
  `n ⊕ n`; `swapP` is the block swap `P`; `gammaB G = P G P` is the time-reversed pair covariance.
* `pairAsym S0 St` is the finite-lag Gaussian pair time asymmetry `𝒜_τ = ½ Tr(Γ_b⁻¹ Γ_f − I)`.
* `gaussKL S1 S2` is the closed-form Kullback–Leibler divergence `KL(𝒩(0,S1) ‖ 𝒩(0,S2))`.
* `lambdaP`, `rotScore` are `Λ_p(τ)` and the quadratic rotational score `𝒬_τ`.
* `qDrift`, `eprOU`, `ouLagCov` are the Ornstein–Uhlenbeck rotational matrix, the modeled
  entropy production rate `Tr(D⁻¹ Q Σ₀⁻¹ Qᵀ)` and the stationary OU lag covariance `Σ₀ exp(τ Aᵀ)`.
* `mOdd`, `cvLLR` are the `P`-odd matrix `(PGP)⁻¹ − G⁻¹` and the split-half held-out
  log-likelihood ratio.
* `condCov`, `teGauss`, `deltaT`, `iSelf` are Gaussian conditional covariances (Schur
  complements), the one-step Gaussian predictive information from the first block into the
  second, the signed predictive asymmetry `Δ𝒯`, and the lagged self-information.
* `fFrac`, `dEff` are the spectral concentration fraction and the effective dimension of the
  power-law spectrum `λ_k = k^{-α}`.

## Explicit constructions used by the counterexamples

* `cyclePath` is the stationary 8-state periodic path `(e₁, 0, e₂, 0, −e₁, 0, −e₂, 0)` in `ℝ²`
  (uniform random phase), `periodicTrial ph` its 3-bin trial starting at phase `ph`.
* `trialFit b` is the fitted pair covariance of one 3-bin trial `b₀, b₁, b₂`: two lag-1
  transitions `(b₀, b₁)`, `(b₁, b₂)` (divided by 2), separate endpoint centering of the starts
  `{b₀, b₁}` and of the ends `{b₁, b₂}`, endpoint-symmetrized marginal
  `Σ̂₀ = ½(Σ̂₀₀ + Σ̂₁₁)` plus ridge `I/4`, and lag block `Σ̂₀₁`.

## Second-order stationary processes and their cross-spectral density

A process is a family `X t w ∈ ℝⁿ` of random vectors, indexed by all real times `t`, on a measure
space with measure `μ` (a probability measure in the statements).

* `secondMoment μ X t s` is the matrix `E[x_t x_sᵀ]`.
* `IsSecondOrderStationary μ X`: square-integrable coordinates, mean zero, and `E[x_t x_sᵀ]`
  unchanged when both times are shifted.
* `autocov μ X τ` is `E[x_t x_{t-τ}ᵀ]`, evaluated at `t = 0`; by stationarity every `t` gives the
  same matrix.
* `IsSecondOrderReversible μ X`: the time-reversed process `x_{-t}` has the same second moments.
* `crossSpectrum R ω` is `S(ω) = ∫ R(τ) e^{-iωτ} dτ` over the real line, entry by entry; `imPart` is
  the entrywise imaginary part and `frobNorm` the Frobenius norm.
* `IsStationaryOU μ X A D S0`: the second-order description of the stationary Ornstein–Uhlenbeck
  process `dx = A x dt + √(2D) dW`.
* `ouAutocov A S0` is its autocovariance function in closed form.
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix MeasureTheory

/-! ## Gaussian pair laws, predictive information and power-law spectra -/

section Pair

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The symmetric part `(M + Mᵀ)/2`. -/
noncomputable def symPart (M : Matrix n n ℝ) : Matrix n n ℝ := (1 / 2 : ℝ) • (M + Mᵀ)

/-- The antisymmetric part `(M − Mᵀ)/2`; for `M = Σ_τ` this is `Q_τ`. -/
noncomputable def antiPart (M : Matrix n n ℝ) : Matrix n n ℝ := (1 / 2 : ℝ) • (M - Mᵀ)

/-- Forward pair covariance `Γ_f = [[Σ₀, Σ_τ], [Σ_τᵀ, Σ₀]]` of `(x_t, x_{t+τ})`. -/
def gammaF (S0 St : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks S0 St Stᵀ S0

/-- The block swap `P = [[0, I], [I, 0]]`. -/
def swapP : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 0 1 1 0

/-- Time-reversed pair covariance `Γ_b = P G P`. -/
def gammaB (G : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ := swapP * G * swapP

/-- Finite-lag Gaussian pair time asymmetry `𝒜_τ = ½ Tr(Γ_b⁻¹ Γ_f − I)` (nats per step). -/
noncomputable def pairAsym (S0 St : Matrix n n ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((gammaB (gammaF S0 St))⁻¹ * gammaF S0 St - 1).trace

/-- `Λ_p(τ) = ½[(Σ₀ − Σ_τᵀ Σ₀⁻¹ Σ_τ) + (Σ₀ − Σ_τ Σ₀⁻¹ Σ_τᵀ)]`. -/
noncomputable def lambdaP (S0 St : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • ((S0 - Stᵀ * S0⁻¹ * St) + (S0 - St * S0⁻¹ * Stᵀ))

/-- Finite-lag quadratic rotational score `𝒬_τ = 2 Tr(Λ_p⁻¹ Q_τ Σ₀⁻¹ Q_τᵀ)` (nats per step). -/
noncomputable def rotScore (S0 St : Matrix n n ℝ) : ℝ :=
  2 * ((lambdaP S0 St)⁻¹ * antiPart St * S0⁻¹ * (antiPart St)ᵀ).trace

/-- Ornstein–Uhlenbeck drift rotational matrix `Q = ½(A Σ₀ − Σ₀ Aᵀ)`. -/
noncomputable def qDrift (A S0 : Matrix n n ℝ) : Matrix n n ℝ := (1 / 2 : ℝ) • (A * S0 - S0 * Aᵀ)

/-- Modeled OU entropy production rate `Φ = Tr(D⁻¹ Q Σ₀⁻¹ Qᵀ)` (nats per unit time). -/
noncomputable def eprOU (D S0 Q : Matrix n n ℝ) : ℝ := (D⁻¹ * Q * S0⁻¹ * Qᵀ).trace

/-- Lag-`τ` cross-covariance `E[x_t x_{t+τ}ᵀ] = Σ₀ exp(τ Aᵀ)` of the stationary OU process
`dx = A x dt + √(2D) dW`, for `τ ≥ 0`. -/
noncomputable def ouLagCov (A S0 : Matrix n n ℝ) (τ : ℝ) : Matrix n n ℝ :=
  S0 * NormedSpace.exp (τ • Aᵀ)

/-- The `P`-odd matrix `M = (P G P)⁻¹ − G⁻¹` of a fitted pair covariance `G`. -/
noncomputable def mOdd (G : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  (gammaB G)⁻¹ - G⁻¹

/-- Unclipped split-half held-out log-likelihood ratio
`¼[Tr(M^(A) Γ̂^(B)) + Tr(M^(B) Γ̂^(A))]` of fitted pair covariances `GA`, `GB`. -/
noncomputable def cvLLR (GA GB : Matrix (n ⊕ n) (n ⊕ n) ℝ) : ℝ :=
  (1 / 4 : ℝ) * ((mOdd GA * GB).trace + (mOdd GB * GA).trace)

/-- Matched time-reversible control `Γ_rev = ½(Γ_f + P Γ_f P)`. -/
noncomputable def gammaRev (G : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  (1 / 2 : ℝ) • (G + gammaB G)

end Pair

/-- Closed-form Kullback–Leibler divergence `KL(𝒩(0,S1) ‖ 𝒩(0,S2))
= ½[Tr(S2⁻¹ S1) − dim + log(det S2 / det S1)]` (nats). -/
noncomputable def gaussKL {m : Type*} [Fintype m] [DecidableEq m] (S1 S2 : Matrix m m ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((S2⁻¹ * S1).trace - Fintype.card m + Real.log (S2.det / S1.det))

section Predictive

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Gaussian conditional covariance `Cov(z_{t+τ} | z_t) = Σ₀ − Σ_τᵀ Σ₀⁻¹ Σ_τ`
(Schur complement), where `Σ_τ = E[z_t z_{t+τ}ᵀ]`. -/
noncomputable def condCov {ι : Type*} [Fintype ι] [DecidableEq ι] (S0 St : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  S0 - Stᵀ * S0⁻¹ * St

/-- One-step Gaussian predictive information from `X` (first block, `m`) into `Y` (second block,
`n`) of `Z = (X, Y)`: `½ log(det Cov(Y_{t+τ} | Y_t) / det Cov(Y_{t+τ} | Y_t, X_t))`. -/
noncomputable def teGauss (S0 St : Matrix (m ⊕ n) (m ⊕ n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    ((condCov S0.toBlocks₂₂ St.toBlocks₂₂).det / (condCov S0 St).toBlocks₂₂.det)

/-- Exchange the roles of the two blocks: reindex `m ⊕ n` as `n ⊕ m`. -/
def swapXY (S : Matrix (m ⊕ n) (m ⊕ n) ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  S.submatrix Sum.swap Sum.swap

/-- Signed one-step Gaussian predictive asymmetry `Δ𝒯_{X→Y}(τ)`. -/
noncomputable def deltaT (S0 St : Matrix (m ⊕ n) (m ⊕ n) ℝ) : ℝ :=
  teGauss S0 St - teGauss (swapXY S0) (swapXY St)

/-- Lagged Gaussian self-information of the first block `X`:
`½ log(det Cov(X_t) / det Cov(X_{t+τ} | X_t))`. -/
noncomputable def iSelf (S0 St : Matrix (m ⊕ n) (m ⊕ n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (S0.toBlocks₁₁.det / (condCov S0.toBlocks₁₁ St.toBlocks₁₁).det)

/-- Cross-block antisymmetric lag covariance
`Q_XY(τ) = ½(E[X_t Y_{t+τ}ᵀ] − E[X_{t+τ} Y_tᵀ])`. -/
noncomputable def qXY (St : Matrix (m ⊕ n) (m ⊕ n) ℝ) : Matrix m n ℝ :=
  (1 / 2 : ℝ) • (St.toBlocks₁₂ - St.toBlocks₂₁ᵀ)

end Predictive

section Spectral

/-- Spectral concentration `f_m(α) = Σ_{k ≤ m} k^{-α} / Σ_{k ≤ K} k^{-α}`. -/
noncomputable def fFrac (K m : ℕ) (α : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ (-α)) / ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-α)

/-- Effective dimension `D_eff(α) = (Σ_k λ_k)² / Σ_k λ_k²` of `λ_k = k^{-α}`, `k = 1, …, K`. -/
noncomputable def dEff (K : ℕ) (α : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-α)) ^ 2 / ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ (-α)) ^ 2

end Spectral

/-! ## The constructions of the counterexamples -/

/-- The 8-state periodic path `(e₁, 0, e₂, 0, −e₁, 0, −e₂, 0)` in `ℝ²`. -/
def cyclePath : Fin 8 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 0], ![0, 1], ![0, 0], ![-1, 0], ![0, 0], ![0, -1], ![0, 0]]

/-- The state of the periodic path at time `k` (indices mod 8). -/
def cycleState (k : ℕ) : Fin 2 → ℝ := cyclePath ⟨k % 8, Nat.mod_lt _ (by norm_num)⟩

/-- The 3-bin trial `(x_ph, x_{ph+1}, x_{ph+2})` of the periodic path started at phase `ph`. -/
def periodicTrial (ph : Fin 8) : Fin 3 → Fin 2 → ℝ := fun t => cycleState (ph.val + t.val)

/-- Fitted pair covariance of one 3-bin trial with separate endpoint centering,
endpoint-symmetrized marginal and ridge `I/4`. -/
noncomputable def trialFit (b : Fin 3 → Fin 2 → ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  let u0 := b 0 - (1 / 2 : ℝ) • (b 0 + b 1)
  let u1 := b 1 - (1 / 2 : ℝ) • (b 0 + b 1)
  let v0 := b 1 - (1 / 2 : ℝ) • (b 1 + b 2)
  let v1 := b 2 - (1 / 2 : ℝ) • (b 1 + b 2)
  let S00 := (1 / 2 : ℝ) • (vecMulVec u0 u0 + vecMulVec u1 u1)
  let S11 := (1 / 2 : ℝ) • (vecMulVec v0 v0 + vecMulVec v1 v1)
  let S01 := (1 / 2 : ℝ) • (vecMulVec u0 v0 + vecMulVec u1 v1)
  gammaF ((1 / 2 : ℝ) • (S00 + S11) + (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) S01

/-! ## Stationary processes and their cross-spectral density -/

section Process

variable {n : Type*} {Ω : Type*} [MeasurableSpace Ω]

/-- The second-moment matrix `E[x_t x_sᵀ]` of a vector process. -/
noncomputable def secondMoment (μ : Measure Ω) (X : ℝ → Ω → n → ℝ) (t s : ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => ∫ w, X t w i * X s w j ∂μ

/-- A zero-mean process with square-integrable coordinates whose second moments `E[x_t x_sᵀ]` do
not change when both times are shifted by the same amount. -/
structure IsSecondOrderStationary (μ : Measure Ω) (X : ℝ → Ω → n → ℝ) : Prop where
  /-- Every coordinate at every time is square integrable. -/
  memLp : ∀ t i, MemLp (fun w => X t w i) 2 μ
  /-- Every coordinate at every time has mean zero. -/
  mean_zero : ∀ t i, ∫ w, X t w i ∂μ = 0
  /-- Second moments are invariant under a common time shift. -/
  shift : ∀ t s h, secondMoment μ X (t + h) (s + h) = secondMoment μ X t s

/-- The autocovariance function `R(τ) = E[x_t x_{t-τ}ᵀ]`, evaluated at `t = 0`. For a second-order
stationary process every time `t` gives the same matrix. -/
noncomputable def autocov (μ : Measure Ω) (X : ℝ → Ω → n → ℝ) (τ : ℝ) : Matrix n n ℝ :=
  secondMoment μ X 0 (-τ)

/-- Second-order reversal symmetry: the time-reversed process `t ↦ x_{-t}` has the same second
moments as the process itself. -/
def IsSecondOrderReversible (μ : Measure Ω) (X : ℝ → Ω → n → ℝ) : Prop :=
  ∀ t s, secondMoment μ X (-t) (-s) = secondMoment μ X t s

/-- The cross-spectral density `S(ω) = ∫ R(τ) e^{-iωτ} dτ` of a matrix-valued function `R`, an
integral over the whole real line for each entry. -/
noncomputable def crossSpectrum (R : ℝ → Matrix n n ℝ) (ω : ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j => ∫ τ : ℝ, (R τ i j : ℂ) * Complex.exp (-(Complex.I * ω * τ))

/-- The entrywise imaginary part of a complex matrix. -/
def imPart (S : Matrix n n ℂ) : Matrix n n ℝ := S.map Complex.im

/-- The Frobenius norm `‖M‖_F = (Σᵢⱼ Mᵢⱼ²)^{1/2}`. -/
noncomputable def frobNorm [Fintype n] (M : Matrix n n ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, M i j ^ 2)

variable [Fintype n] [DecidableEq n]

/-- The second-order description of the stationary Ornstein–Uhlenbeck process
`dx = A x dt + √(2D) dW` with stationary covariance `S0`: the process is second-order stationary,
has covariance `S0`, satisfies the stationary Lyapunov equation `A S0 + S0 Aᵀ = -2D`, and for every
`τ ≥ 0` the increment `x_{s+τ} - exp(τA) x_s`, which for the stochastic differential equation is the
noise integral `∫ exp((s+τ-u)A) √(2D) dW_u` over `(s, s+τ]`, is uncorrelated with `x_s`. The stochastic
differential equation itself is not formalized: these properties are the definition, and a process that
has them need not be Gaussian. -/
structure IsStationaryOU (μ : Measure Ω) (X : ℝ → Ω → n → ℝ) (A D S0 : Matrix n n ℝ) : Prop
    extends IsSecondOrderStationary μ X where
  /-- The covariance at one time is `S0`. -/
  cov_eq : secondMoment μ X 0 0 = S0
  /-- The stationary Lyapunov equation. -/
  lyapunov : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D
  /-- The noise increment after time `s` is uncorrelated with the state at time `s`. -/
  increment : ∀ s τ, 0 ≤ τ → ∀ i j,
    ∫ w, (X (s + τ) w i - (NormedSpace.exp (τ • A) *ᵥ X s w) i) * X s w j ∂μ = 0

/-- The autocovariance function `R(τ) = E[x_t x_{t-τ}ᵀ]` of the stationary Ornstein–Uhlenbeck
process: `exp(τA) S0` for `τ ≥ 0` and `S0 exp(-τ Aᵀ)` for `τ < 0`. -/
noncomputable def ouAutocov (A S0 : Matrix n n ℝ) (τ : ℝ) : Matrix n n ℝ :=
  if 0 ≤ τ then NormedSpace.exp (τ • A) * S0 else S0 * NormedSpace.exp ((-τ) • Aᵀ)

end Process

end SpikingTimeAsymmetry

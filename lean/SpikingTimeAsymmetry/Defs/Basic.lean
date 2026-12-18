-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Definitions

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
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix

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
`dx = A x dt + √(2D) dW`. -/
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

end SpikingTimeAsymmetry

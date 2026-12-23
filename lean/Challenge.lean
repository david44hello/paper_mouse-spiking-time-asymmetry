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
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Mouse spiking time asymmetry: the compared theorems

This file imports only Mathlib. It repeats the definitions of the library `SpikingTimeAsymmetry` (file `Defs.lean`) and
states the theorems of Section 2 of the paper, Propositions 1, 2, 3(b) and 3(c) and three claims of the setup, with open proofs.
The library proves all of them.

Where mathematics has no value, Lean gives one: a quotient by zero, the inverse of a singular matrix and the integral of a
function that is not integrable are 0. A few identities hold for all matrices or processes, also in these cases.
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix MeasureTheory ProbabilityTheory Filter Topology InformationTheory

/-! ## Definitions -/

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

/-! ## The theorems -/

section Prop1

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Section 2 setup -/

/-- Section 2 setup: `Γ_f ≻ 0` implies `Λ_p(τ) ≻ 0` (both summands are Schur complements of
positive definite pair covariances). -/
theorem setup_lambdaP_posDef (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    (lambdaP S0 St).PosDef := by
  sorry

/-- Section 2: at finite lag `𝒬_τ ≠ 𝒜_τ` in general. For the stationary 2D OU process with
`Σ₀ = diag(4, 1)`, `D = [[2, 1], [1, 2]]`, `J = [[0, −1], [1, 0]]`, `A = (−D + J) Σ₀⁻¹` and `τ = 0.5`,
`𝒜_{0.5} = 0.201929` and `𝒬_{0.5} = 0.164575` nats/step (to the printed six decimals). -/
theorem setup_finite_lag_example :
    let S0 : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 1]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := (-D + J) * S0⁻¹
    A * S0 + S0 * Aᵀ = -(2 : ℝ) • D ∧ (gammaF S0 (ouLagCov A S0 (1 / 2))).PosDef ∧
      |pairAsym S0 (ouLagCov A S0 (1 / 2)) - 0.201929| < 5e-7 ∧
      |rotScore S0 (ouLagCov A S0 (1 / 2)) - 0.164575| < 5e-7 := by
  sorry

/-- Section 2: a moment-matched Gaussian divergence does not lower-bound the true pair divergence.
For `Γ_f ≻ 0` and `0 < ε < 1`, the pair law equal to the Gaussian `𝒩(0, Γ_f)` rescaled by `ε^{-1/2}` with
probability `ε` and to the zero pair with probability `1 − ε` has second moments `Γ_f` (hence the
same `Σ₀`, `Σ_τ` and fitted `𝒜_τ`); the law of its time-reversed pair is the same mixture built from
`Γ_b`; and its true pair divergence is `ε 𝒜_τ`. -/
theorem setup_mixture_counterexample (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let mix : Matrix (n ⊕ n) (n ⊕ n) ℝ → Measure (EuclideanSpace ℝ (n ⊕ n)) := fun G =>
      ENNReal.ofReal ε • (multivariateGaussian 0 G).map (fun x => (Real.sqrt ε)⁻¹ • x) +
        ENNReal.ofReal (1 - ε) • Measure.dirac 0
    let rev : EuclideanSpace ℝ (n ⊕ n) → EuclideanSpace ℝ (n ⊕ n) :=
      fun x => WithLp.toLp 2 (fun i => x (Sum.swap i))
    (∀ i j, ∫ x, x i * x j ∂(mix (gammaF S0 St)) = gammaF S0 St i j) ∧
    (mix (gammaF S0 St)).map rev = mix (gammaB (gammaF S0 St)) ∧
    klDiv (mix (gammaF S0 St)) (mix (gammaB (gammaF S0 St))) =
      ENNReal.ofReal (ε * pairAsym S0 St) := by
  sorry

/-- Section 2, the same example for whole trajectories of `T` time bins. `S ≻ 0` is the covariance of a
centered Gaussian trajectory with coordinates `(t, k)`, bin `t` and component `k`, and `Srev` the covariance of
the time-reversed trajectory. For `0 < ε < 1` the mixture of the trajectory rescaled by `ε^{-1/2}`, with
probability `ε`, and the zero trajectory has second moments `S`. Its time reversal is the same mixture built
from `Srev`. Its path divergence from its own time reversal is `ε` times the path divergence of the
Gaussian trajectory, which is the finite closed form `gaussKL S Srev`. -/
theorem setup_mixture_trajectory {T : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix (Fin T × n) (Fin T × n) ℝ) (hS : S.PosDef) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let mix : Matrix (Fin T × n) (Fin T × n) ℝ → Measure (EuclideanSpace ℝ (Fin T × n)) := fun G =>
      ENNReal.ofReal ε • (multivariateGaussian 0 G).map (fun x => (Real.sqrt ε)⁻¹ • x) +
        ENNReal.ofReal (1 - ε) • Measure.dirac 0
    let rev : EuclideanSpace ℝ (Fin T × n) → EuclideanSpace ℝ (Fin T × n) :=
      fun x => WithLp.toLp 2 (fun i => x (Fin.rev i.1, i.2))
    let Srev : Matrix (Fin T × n) (Fin T × n) ℝ :=
      Matrix.of fun i j => S (Fin.rev i.1, i.2) (Fin.rev j.1, j.2)
    (∀ i j, ∫ x, x i * x j ∂(mix S) = S i j) ∧ (mix S).map rev = mix Srev ∧
      klDiv (mix S) (mix Srev) = ENNReal.ofReal (ε * gaussKL S Srev) ∧
      klDiv (multivariateGaussian 0 S) (multivariateGaussian 0 Srev) =
        ENNReal.ofReal (gaussKL S Srev) := by
  sorry

/-! ### Proposition 1(a) -/

/-- Proposition 1(a): `P² = I` and `det Γ_b = det(P Γ_f P) = det Γ_f`. -/
theorem prop_1a_det (G : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (swapP : Matrix (n ⊕ n) (n ⊕ n) ℝ) * swapP = 1 ∧ (gammaB G).det = G.det := by
  sorry

/-- Proposition 1(a), Eq. (1), for `Γ_f ≻ 0`: `½ Tr(Γ_b⁻¹ Γ_f − I) = ½ Tr(Γ_b⁻¹ (Γ_f − Γ_b))`. -/
theorem prop_1a_trace_form (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    pairAsym S0 St =
      (1 / 2 : ℝ) * ((gammaB (gammaF S0 St))⁻¹ * (gammaF S0 St - gammaB (gammaF S0 St))).trace := by
  sorry

/-- Proposition 1(a), Eq. (1), for `Γ_f ≻ 0`: the closed-form Gaussian divergence `KL(p_f ‖ p_b)` equals
`𝒜_τ = ½ Tr(Γ_b⁻¹ Γ_f − I)`, because `det Γ_b = det Γ_f` removes the log-determinant term. -/
theorem prop_1a_gaussKL (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    gaussKL (gammaF S0 St) (gammaB (gammaF S0 St)) = pairAsym S0 St := by
  sorry

/-- Proposition 1(a), Eq. (1): `𝒜_τ ≥ 0` for `Γ_f ≻ 0`. -/
theorem prop_1a_nonneg (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    0 ≤ pairAsym S0 St := by
  sorry

/-- Proposition 1(a): `𝒜_τ = 0 ⟺ Q_τ = 0` for `Γ_f ≻ 0`. -/
theorem prop_1a_eq_zero_iff (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    pairAsym S0 St = 0 ↔ antiPart St = 0 := by
  sorry

/-- Proposition 1(a), remark: vanishing at one lag does not imply process-wide detailed balance. The
example is stated for covariances: the two-dimensional stationary OU process with `Σ₀ = D = I` and
drift `A = [[−1, −π], [π, −1]]` has lag covariance `Σ_τ = Σ₀ exp(τ Aᵀ)`, `τ ≥ 0`. It satisfies the Lyapunov equation and has `Γ_f ≻ 0` at every
lag `τ > 0`. At `τ = 1` both `Q_τ` and `𝒜_τ` are zero, while at `τ = 1/2` one has `Q_τ ≠ 0` and
`𝒜_τ > 0`. -/
theorem prop_1a_single_lag_remark :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -Real.pi; Real.pi, -1]
    A * 1 + 1 * Aᵀ = -(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∀ τ, 0 < τ → (gammaF 1 (ouLagCov A 1 τ)).PosDef) ∧
      antiPart (ouLagCov A 1 1) = 0 ∧ pairAsym 1 (ouLagCov A 1 1) = 0 ∧
      antiPart (ouLagCov A 1 (1 / 2)) ≠ 0 ∧ 0 < pairAsym 1 (ouLagCov A 1 (1 / 2)) := by
  sorry

/-- Proposition 1(a), standard Gaussian Kullback–Leibler form: for centered nondegenerate Gaussian
measures on `ℝ^ι`, `KL(𝒩(0, S1) ‖ 𝒩(0, S2)) = ½[Tr(S2⁻¹ S1) − dim + log(det S2 / det S1)]` (nats). -/
theorem prop_1a_gaussian_klDiv {ι : Type*} [Fintype ι] [DecidableEq ι] (S1 S2 : Matrix ι ι ℝ)
    (h1 : S1.PosDef) (h2 : S2.PosDef) :
    klDiv (multivariateGaussian 0 S1) (multivariateGaussian 0 S2) =
      ENNReal.ofReal (gaussKL S1 S2) := by
  sorry

/-- Proposition 1(a), Eq. (1), as a Kullback–Leibler divergence of Gaussian measures, for `Γ_f ≻ 0`:
`KL(𝒩(0, Γ_f) ‖ 𝒩(0, Γ_b)) = 𝒜_τ`. -/
theorem prop_1a_klDiv (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    klDiv (multivariateGaussian 0 (gammaF S0 St)) (multivariateGaussian 0 (gammaB (gammaF S0 St))) =
      ENNReal.ofReal (pairAsym S0 St) := by
  sorry

/-! ### Proposition 1(b) -/

/-- Proposition 1(b): if `A Σ₀ + Σ₀ Aᵀ = −2D` (stationary Lyapunov equation) and `Σ₀ ≻ 0`,
then `A = (−D + Q) Σ₀⁻¹` with `Q = ½(A Σ₀ − Σ₀ Aᵀ)`. -/
theorem prop_1b_drift (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    A = (-D + qDrift A S0) * S0⁻¹ := by
  sorry

/-- Proposition 1(b), Eq. (2), last equality: `Tr(D⁻¹ Q Σ₀⁻¹ Qᵀ) = ‖D^{-1/2} Q Σ₀^{-1/2}‖_F²`,
for symmetric invertible square roots `R` of `D` and `S` of `Σ₀`. -/
theorem prop_1b_frobenius (D S0 Q R S : Matrix n n ℝ) (hR : Rᵀ = R) (hS : Sᵀ = S)
    (hRR : R * R = D) (hSS : S * S = S0) (hRu : IsUnit R.det) (hSu : IsUnit S.det) :
    eprOU D S0 Q = ∑ i, ∑ j, ((R⁻¹ * Q * S⁻¹) i j) ^ 2 := by
  sorry

/-- Proposition 1(b), Eq. (2): for the stationary OU process (`Σ₀ ≻ 0`, `D ≻ 0`,
`A Σ₀ + Σ₀ Aᵀ = −2D`, lag covariance `Σ_τ = Σ₀ exp(τ Aᵀ)`), `lim_{τ→0⁺} 𝒬_τ / τ = Φ_OU`. -/
theorem prop_1b_limit_rotScore (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    Tendsto (fun τ : ℝ => rotScore S0 (ouLagCov A S0 τ) / τ) (𝓝[>] 0)
      (𝓝 (eprOU D S0 (qDrift A S0))) := by
  sorry

/-- Proposition 1(b), Eq. (2): for the stationary OU process (`Σ₀ ≻ 0`, `D ≻ 0`, `A Σ₀ + Σ₀ Aᵀ = −2D`, lag
covariance `Σ_τ = Σ₀ exp(τ Aᵀ)`), `lim_{τ→0⁺} 𝒜_τ / τ = Φ_OU`. -/
theorem prop_1b_limit_pairAsym (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    Tendsto (fun τ : ℝ => pairAsym S0 (ouLagCov A S0 τ) / τ) (𝓝[>] 0)
      (𝓝 (eprOU D S0 (qDrift A S0))) := by
  sorry

/-- Proposition 1(b): for `Σ₀ ≻ 0`, `D ≻ 0` and `A Σ₀ + Σ₀ Aᵀ = −2D` the pair covariance `Γ_f` of the
stationary OU process is positive definite at every lag `τ > 0`. So `𝒜_τ` is the Kullback–Leibler
divergence of the two Gaussian pair laws at every `τ > 0`, not only the trace form. -/
theorem prop_1b_pair_posDef (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) (τ : ℝ) (hτ : 0 < τ) :
    (gammaF S0 (ouLagCov A S0 τ)).PosDef ∧
      klDiv (multivariateGaussian 0 (gammaF S0 (ouLagCov A S0 τ)))
        (multivariateGaussian 0 (gammaB (gammaF S0 (ouLagCov A S0 τ)))) =
        ENNReal.ofReal (pairAsym S0 (ouLagCov A S0 τ)) := by
  sorry

/-! ### Proposition 1(c) -/

/-- Proposition 1(c): for invertible `G` the matrix `M = (P G P)⁻¹ − G⁻¹` is `P`-odd, `P M P = −M`, and hence
`Tr(M H) = 0` for every swap-invariant `H = P H P`. -/
theorem prop_1c_parity (G H : Matrix (n ⊕ n) (n ⊕ n) ℝ) (hG : IsUnit G.det)
    (hH : gammaB H = H) :
    gammaB (mOdd G) = -mOdd G ∧ (mOdd G * H).trace = 0 := by
  sorry

/-- Proposition 1(c): for strictly independent halves whose fitted pair covariances `Γ̂^(A)`,
`Γ̂^(B)` and `P`-odd matrices `M^(A)`, `M^(B)` are integrable and whose expected fitted
estimators are swap-invariant, `E[cv-LLR_{A,B}(τ)] = 0` in finite samples. `cvLLR` is the paper's
log-likelihood ratio where the fitted covariances are positive definite. The theorem does not ask for that:
for a singular fit Lean takes the inverse to be `0`. -/
theorem prop_1c_expectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (GA GB : Ω → Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (hGA : Measurable GA) (hGB : Measurable GB) (hind : IndepFun GA GB μ)
    (hintA : ∀ i j, Integrable (fun ω => GA ω i j) μ)
    (hintB : ∀ i j, Integrable (fun ω => GB ω i j) μ)
    (hintMA : ∀ i j, Integrable (fun ω => mOdd (GA ω) i j) μ)
    (hintMB : ∀ i j, Integrable (fun ω => mOdd (GB ω) i j) μ)
    (hswapA : gammaB (Matrix.of fun i j => ∫ ω, GA ω i j ∂μ) =
      Matrix.of fun i j => ∫ ω, GA ω i j ∂μ)
    (hswapB : gammaB (Matrix.of fun i j => ∫ ω, GB ω i j ∂μ) =
      Matrix.of fun i j => ∫ ω, GB ω i j ∂μ) :
    ∫ ω, cvLLR (GA ω) (GB ω) ∂μ = 0 := by
  sorry

/-- Proposition 1(c), Counterexample (i): on the stationary 8-state periodic path
`(e₁, 0, e₂, 0, −e₁, 0, −e₂, 0)` with uniform random phase, the lag-one pair law is exactly
reversible, every fitted pair covariance of a 3-bin trial (separate endpoint centering,
endpoint-symmetrized marginal, ridge `I/4`) is strictly positive definite, and yet the exact
expected split-half log-likelihood ratio over two independent uniform phases is `1/5 ≠ 0`. -/
theorem prop_1c_counterexample_i :
    (∀ g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ,
      ∑ k : Fin 8, g (cycleState k.val) (cycleState (k.val + 1)) =
        ∑ k : Fin 8, g (cycleState (k.val + 1)) (cycleState k.val)) ∧
    (∀ ph : Fin 8, (trialFit (periodicTrial ph)).PosDef) ∧
    (1 / 64 : ℝ) * ∑ a : Fin 8, ∑ b : Fin 8,
      cvLLR (trialFit (periodicTrial a)) (trialFit (periodicTrial b)) = 1 / 5 := by
  sorry

/-- Proposition 1(c), Counterexample (ii): subtracting the pooled mean of two trials forces
`r₁ = −r₂`; when both halves therefore share one fitted pair covariance `Γ_f ≻ 0`, the split-half
log-likelihood ratio collapses to the plug-in divergence `𝒜_τ ≥ 0`. -/
theorem prop_1c_counterexample_ii {V : Type*} [AddCommGroup V] [Module ℝ V] (r1 r2 : V)
    (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    r1 - (1 / 2 : ℝ) • (r1 + r2) = -(r2 - (1 / 2 : ℝ) • (r1 + r2)) ∧
    cvLLR (gammaF S0 St) (gammaF S0 St) = pairAsym S0 St ∧ 0 ≤ pairAsym S0 St := by
  sorry

/-- Proposition 1(c), Counterexample (ii), from the two trials to the log-likelihood ratio. `x₁`, `x₂` are
two trials, and `fit` assigns a fitted pair covariance to a residual trial. It does not change when the
residual changes sign, as for every covariance built from products of two residual entries. After
subtraction of the pooled mean `½(x₁ + x₂)` from both trials, if the fit of the first residual is
`Γ_f ≻ 0`, the split-half log-likelihood ratio equals the plug-in divergence `𝒜_τ`, and this is positive
exactly when `Q_τ ≠ 0`. -/
theorem prop_1c_counterexample_ii_fit {V : Type*} [AddCommGroup V] [Module ℝ V]
    (fit : V → Matrix (n ⊕ n) (n ⊕ n) ℝ) (heven : ∀ r, fit (-r) = fit r) (x1 x2 : V)
    (S0 St : Matrix n n ℝ) (hfit : fit (x1 - (1 / 2 : ℝ) • (x1 + x2)) = gammaF S0 St)
    (h : (gammaF S0 St).PosDef) :
    cvLLR (fit (x1 - (1 / 2 : ℝ) • (x1 + x2))) (fit (x2 - (1 / 2 : ℝ) • (x1 + x2))) =
      pairAsym S0 St ∧ (0 < pairAsym S0 St ↔ antiPart St ≠ 0) := by
  sorry

/-- Proposition 1(c), a condition for integrability: if all eigenvalues of the assembled fitted covariance
are at least `c > 0` almost surely (`Γ̂ − c I` is positive semidefinite), every entry of the `P`-odd matrix `M`
is integrable. -/
theorem prop_1c_integrable_of_lower_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : Ω → Matrix (n ⊕ n) (n ⊕ n) ℝ) (hG : Measurable G) (c : ℝ)
    (hc : 0 < c) (hlow : ∀ᵐ ω ∂μ, (G ω - c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)).PosSemidef)
    (i j : n ⊕ n) : Integrable (fun ω => mOdd (G ω) i j) μ := by
  sorry

/-- Proposition 1(c), a condition for swap-invariance: if the law of a half is invariant under time
reversal `rev` and the fit is reversal-equivariant (reversal of the data swaps the two blocks of the fitted
covariance) with integrable entries, the expected fitted covariance is swap-invariant. Expectations are
entrywise integrals. -/
theorem prop_1c_swap_of_reversal {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Ω → β) (hr : Measurable r) (rev : β → β)
    (hrev : Measurable rev)
    (hinv : μ.map (fun ω => rev (r ω)) = μ.map r) (fit : β → Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (hfit : Measurable fit) (hint : ∀ i j, Integrable (fun ω => fit (r ω) i j) μ)
    (hequiv : ∀ x, fit (rev x) = gammaB (fit x)) :
    gammaB (Matrix.of fun i j => ∫ ω, fit (r ω) i j ∂μ) =
      Matrix.of fun i j => ∫ ω, fit (r ω) i j ∂μ := by
  sorry

/-- Proposition 1(c): separate endpoint centering is reversal-equivariant. For the 3-bin trial fit `trialFit`
(separate endpoint centering, endpoint-symmetrized marginal, ridge `I/4`), reversal of the trial swaps the two
blocks of the fitted pair covariance. -/
theorem prop_1c_centering_equivariant (b : Fin 3 → Fin 2 → ℝ) :
    trialFit (fun t => b (Fin.rev t)) = gammaB (trialFit b) := by
  sorry

/-- Proposition 1(c): swap-invariance of the expected fit of one half alone is not sufficient. Half `A` has
the fixed fit `Γ_f` with `Σ₀ = I` and lag block `½ [[0, 1], [−1, 0]]`. Half `B` takes the lag blocks
`½, −¼, −¼` times the same matrix with probability `1/3` each, so its expected fit is the identity matrix,
which is swap-invariant. All fits are positive definite, and the expected split-half log-likelihood ratio
is `2/45 ≠ 0`. -/
theorem prop_1c_single_half_insufficient :
    let fitted : ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fun x => gammaF 1 (x • !![0, 1; -1, 0])
    let GA := fitted (1 / 2)
    let GB : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      ![fitted (1 / 2), fitted (-1 / 4), fitted (-1 / 4)]
    GA.PosDef ∧ (∀ k, (GB k).PosDef) ∧
      gammaB ((1 / 3 : ℝ) • ∑ k, GB k) = (1 / 3 : ℝ) • ∑ k, GB k ∧
      (1 / 3 : ℝ) * ∑ k, cvLLR GA (GB k) = 2 / 45 := by
  sorry

/-- Proposition 1(c): a ridge `ε I` on the endpoint-symmetrized marginal block alone does not keep the
assembled matrix away from singular ones. For every `ε > 0` there is one transition `a → b` in `ℝ²` for which
the marginal block with ridge is positive definite and the assembled matrix has determinant `0`. The blocks
are the products of the two states, without endpoint centering. -/
theorem prop_1c_ridge_insufficient (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : Fin 2 → ℝ,
      ((1 / 2 : ℝ) • (vecMulVec a a + vecMulVec b b) + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      (gammaF ((1 / 2 : ℝ) • (vecMulVec a a + vecMulVec b b) + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (vecMulVec a b)).det = 0 := by
  sorry

end Prop1

/-! ### Proposition 1(d) -/

/-- Proposition 1(d): joint independence of the neuron-indexed trial-trajectory arrays together
with within-condition trial exchangeability of each array is a sufficient model for invariance
of the trial-by-neuron array under independent within-condition whole-trajectory permutations. -/
theorem prop_1d_sufficient {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (R : ι → Ω → β) (hR : ∀ i, Measurable (R i))
    (hind : iIndepFun R μ) (σ : ι → β → β) (hσ : ∀ i, Measurable (σ i))
    (hexch : ∀ i, μ.map (fun ω => σ i (R i ω)) = μ.map (R i)) :
    μ.map (fun ω i => σ i (R i ω)) = μ.map (fun ω i => R i ω) := by
  sorry

/-- Proposition 1(d): within-trial independence alone is insufficient. With independent fair bits
`A, B` and the two trials `X = (A, B)`, `Y = (B, A)`, each trial has independent entries and the
two trials are exchangeable, `Y₁ = X₂` holds surely, swapping `Y`'s trials gives
`P(Y₂ = X₂) = 1/2`, and a uniformly random permutation (including the identity) gives `3/4`.
Probabilities are counts over the four equally likely outcomes `(A, B)`. -/
theorem prop_1d_bits :
    let X : Bool × Bool → Fin 2 → Bool := fun ω => ![ω.1, ω.2]
    let Y : Bool × Bool → Fin 2 → Bool := fun ω => ![ω.2, ω.1]
    (∀ (t : Fin 2) (a b : Bool),
      4 * (Finset.univ.filter fun ω => X ω t = a ∧ Y ω t = b).card =
        (Finset.univ.filter fun ω => X ω t = a).card *
          (Finset.univ.filter fun ω => Y ω t = b).card) ∧
    (∀ x y : Fin 2 → Bool,
      (Finset.univ.filter fun ω => X ω = x ∧ Y ω = y).card =
        (Finset.univ.filter fun ω => X ω ∘ Equiv.swap 0 1 = x ∧ Y ω ∘ Equiv.swap 0 1 = y).card) ∧
    (∀ ω, Y ω 0 = X ω 1) ∧
    ((Finset.univ.filter fun ω => Y ω 1 = X ω 1).card : ℚ) / 4 = 1 / 2 ∧
    (((Finset.univ.filter fun ω => Y ω 0 = X ω 1).card : ℚ) / 4 +
      ((Finset.univ.filter fun ω => Y ω 1 = X ω 1).card : ℚ) / 4) / 2 = 3 / 4 := by
  sorry

/-- Proposition 1(d): fixed-time pointwise independence is insufficient. For independent
standard normals `A, B, E, F` and `X₀ = A`, `Y₀ = B`, `X₁ = ½B + (√3/2)E`, `Y₁ = −½A + (√3/2)F`,
the pair covariance of `(X₀, Y₀, X₁, Y₁)` is `C Cᵀ = Γ_f` with `Σ₀ = I` (so `X_t ⊥ Y_t` at each
fixed time) and `Σ₁ = [[0, −½], [½, 0]]`. The joint covariance `Γ_f` is positive definite, and
`𝒜₁ = 4/3` nats, while each neuron's own marginal pair divergence is `0`. -/
theorem prop_1d_pointwise_counterexample :
    let C : Matrix (Fin 2 ⊕ Fin 2) (Fin 4) ℝ :=
      Matrix.fromRows !![1, 0, 0, 0; 0, 1, 0, 0]
        !![0, 1 / 2, Real.sqrt 3 / 2, 0; -1 / 2, 0, 0, Real.sqrt 3 / 2]
    let S1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1 / 2; 1 / 2, 0]
    C * Cᵀ = gammaF 1 S1 ∧ (gammaF 1 S1).PosDef ∧ pairAsym 1 S1 = 4 / 3 ∧
      pairAsym (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 0 := by
  sorry

/-- Proposition 1(d): under the array-level product model, cross-neuron lag covariance vanishes:
for independent trajectories `X`, `Y` and any times `s`, `t`, `Cov(X_s, Y_t) = 0`. -/
theorem prop_1d_product_cov {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω → T → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y μ) (s t : T) (hXs : Integrable (fun ω => X ω s) μ)
    (hYt : Integrable (fun ω => Y ω t) μ) :
    ∫ ω, (X ω s - ∫ ω', X ω' s ∂μ) * (Y ω t - ∫ ω', Y ω' t ∂μ) ∂μ = 0 := by
  sorry

/-- Proposition 1(d): under the array-level product model within each condition `c`, the covariance pooled
over finitely many conditions with weights `p c`, after removal of the conditional means, vanishes. -/
theorem prop_1d_pooled_cov {Ω T C : Type*} [MeasurableSpace Ω] [Fintype C] (μ : C → Measure Ω)
    [∀ c, IsProbabilityMeasure (μ c)] (p : C → ℝ) (X Y : Ω → T → ℝ) (hX : Measurable X)
    (hY : Measurable Y) (hind : ∀ c, IndepFun X Y (μ c)) (s t : T)
    (hXs : ∀ c, Integrable (fun ω => X ω s) (μ c)) (hYt : ∀ c, Integrable (fun ω => Y ω t) (μ c)) :
    ∑ c, p c * ∫ ω, (X ω s - ∫ ω', X ω' s ∂(μ c)) * (Y ω t - ∫ ω', Y ω' t ∂(μ c)) ∂(μ c) = 0 := by
  sorry

/-- Proposition 1(d): permutation invariance does not imply independence. The first part holds for every
draw, the other two are values at covariance level for the Gaussian draw named below. If one two-neuron, two-bin draw
`z` is copied into every trial, the array does not change under any trial permutations, chosen separately
for the two neurons. For the draw of `prop_1d_pointwise_counterexample` (`Σ₀ = I`, lag covariance
`[[0, −½], [½, 0]]`) the joint divergence is `4/3` nats and each neuron's marginal divergence is `0`. -/
theorem prop_1d_copied_draw {N : Type*} (z : Fin 2 → Fin 2 → ℝ) (π : Fin 2 → Equiv.Perm N) :
    let copied : Fin 2 → N → Fin 2 → ℝ := fun neuron _ => z neuron
    let S1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1 / 2; 1 / 2, 0]
    (fun neuron trial => copied neuron (π neuron trial)) = copied ∧ pairAsym 1 S1 = 4 / 3 ∧
      ∀ neuron, pairAsym (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of fun _ _ => S1 neuron neuron) = 0 := by
  sorry

/-- Proposition 1(d): permuting one neuron's intact trial trajectories preserves its trial
multiset, its PSTH, and its trial-summed products at every pair of times (variance envelope
and autocorrelation). -/
theorem prop_1d_pointwise_preserved {N T : Type*} [Fintype N] (r : N → T → ℝ)
    (π : Equiv.Perm N) (s t : T) :
    Multiset.map (fun i => r (π i)) Finset.univ.val = Multiset.map r Finset.univ.val ∧
    ∑ i, r (π i) t = ∑ i, r i t ∧ ∑ i, r (π i) s * r (π i) t = ∑ i, r i s * r i t := by
  sorry

/-! ### Proposition 2(a) -/

section Prop2

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Proposition 2(a): joint independence of the probe-`X` and probe-`Y` trial arrays together
with within-condition exchangeability of the probe-`Y` array is a sufficient model for
invariance under within-condition probe-`Y` permutations. -/
theorem prop_2a_sufficient {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → α) (Y : Ω → β)
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ) (σ : β → β)
    (hσ : Measurable σ) (hexch : μ.map (fun ω => σ (Y ω)) = μ.map Y) :
    μ.map (fun ω => (X ω, σ (Y ω))) = μ.map (fun ω => (X ω, Y ω)) := by
  sorry

/-- Proposition 2(a): under a product pair law (block-diagonal lag-0 and lag-`τ` covariances of
`Z = (X, Y)`) with positive definite pair covariances of `X` and of `Y`, the population Gaussian pair divergence is additive,
`𝒜_τ(X, Y) = 𝒜_τ(X) + 𝒜_τ(Y)`, i.e. `Δ𝒜_inter = 0`. -/
theorem prop_2a_additive (S0X StX : Matrix m m ℝ) (S0Y StY : Matrix n n ℝ)
    (hX : (gammaF S0X StX).PosDef) (hY : (gammaF S0Y StY).PosDef) :
    pairAsym (fromBlocks S0X 0 0 S0Y) (fromBlocks StX 0 0 StY) =
      pairAsym S0X StX + pairAsym S0Y StY := by
  sorry

/-! ### Proposition 2(b) -/

/-- Proposition 2(b): under detailed balance (`Σ_τ = Σ_τᵀ`) the cross-block antisymmetric lag
covariance vanishes, `Q_XY(τ) = 0`. -/
theorem prop_2b_qXY_zero (St : Matrix (m ⊕ n) (m ⊕ n) ℝ) (h : Stᵀ = St) : qXY St = 0 := by
  sorry

/-- Proposition 2(b): `Δ𝒯` is strictly antisymmetric, `Δ𝒯_{Y→X} = −Δ𝒯_{X→Y}`. This holds for all matrices.
`deltaT` is the paper's quantity when `Γ_f ≻ 0`. -/
theorem prop_2b_deltaT_antisymm (S0 St : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    deltaT (swapXY S0) (swapXY St) = -deltaT S0 St := by
  sorry

/-- Proposition 2(b): `Δ𝒯` can be nonzero under exact detailed balance. For the stationary
reversible Gaussian VAR(1) with `Σ₀ = I₂`, symmetric `M = [[0.6, 0.3], [0.3, 0.2]]` and innovation
covariance `I − M² ≻ 0`, the lag covariance `Σ₁ = Mᵀ` has `Q₁ = 0`, yet
`Δ𝒯_{1→2} = ½ log(55/58) ≈ −0.02655` nats. -/
theorem prop_2b_reversible_var :
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      fromBlocks !![3 / 5] !![3 / 10] !![3 / 10] !![1 / 5]
    (1 - M * Mᵀ).PosDef ∧ (gammaF 1 Mᵀ).PosDef ∧ antiPart Mᵀ = 0 ∧
      deltaT 1 Mᵀ = (1 / 2 : ℝ) * Real.log (55 / 58) ∧ |deltaT 1 Mᵀ - (-0.02655)| < 1e-5 := by
  sorry

/-- Proposition 2(b), all lags of the reversible example, as matrix algebra: for symmetric `M` the matrix
`(M^k)ᵀ` has antisymmetric part `0` for every `k`. For a stationary VAR(1) with `Σ₀ = I` this matrix is the lag-`k`
covariance, so `Q_k = 0`. -/
theorem prop_2b_symmetric_var_all_lags {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (k : ℕ) : antiPart ((M ^ k)ᵀ) = 0 := by
  sorry

/-- Proposition 2(b): if `Γ_f ≻ 0`, then `Γ_rev = ½(Γ_f + P Γ_f P)` is positive definite, has
`Q_τ ≡ 0`, preserves the lag-zero covariance, and replaces the lag block by its symmetric part. -/
theorem prop_2b_gammaRev (S0 St : Matrix (m ⊕ n) (m ⊕ n) ℝ) (h : (gammaF S0 St).PosDef) :
    gammaRev (gammaF S0 St) = gammaF S0 (symPart St) ∧ (gammaRev (gammaF S0 St)).PosDef ∧
      antiPart (symPart St) = 0 := by
  sorry

/-- Proposition 2(b): `Γ_rev` preserves the symmetric parts of the within-region lag blocks and
the `XY` block `½(E[X_t Y_{t+τ}ᵀ] + E[X_{t+τ} Y_tᵀ])` of the symmetric part of the full lag
matrix, also when `dim X ≠ dim Y`. -/
theorem prop_2b_gammaRev_blocks (St : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    (symPart St).toBlocks₁₁ = symPart St.toBlocks₁₁ ∧
    (symPart St).toBlocks₂₂ = symPart St.toBlocks₂₂ ∧
    (symPart St).toBlocks₁₂ = (1 / 2 : ℝ) • (St.toBlocks₁₂ + St.toBlocks₂₁ᵀ) := by
  sorry

/-- Proposition 2(b): symmetrization zeroes antisymmetric within-region lag blocks. For the
stationary 4D Gaussian VAR with `Σ₀ = I₄`, within-`X` lag block `[[0, 0.4], [−0.4, 0]]` and all
other lag blocks zero, `Γ_f ≻ 0`, `I_self(X) = −log 0.84 ≈ 0.17435` nats, and after symmetrization
the within-`X` lag block is `0` and `I_self(X) = 0`. -/
theorem prop_2b_isSelf_example :
    let St : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks !![0, 2 / 5; -2 / 5, 0] 0 0 0
    (gammaF 1 St).PosDef ∧ iSelf 1 St = -Real.log (21 / 25) ∧
      |iSelf 1 St - 0.17435| < 1e-5 ∧ (symPart St).toBlocks₁₁ = 0 ∧ iSelf 1 (symPart St) = 0 := by
  sorry

/-- Proposition 2(b): `Δ𝒯_obs − Δ𝒯_rev` is not an identified time-odd decomposition. For the
stationary VAR(1) with `Σ₀ = I₂` and `M = [[0.6, 0.3], [−0.3, 0.2]]` (lag covariance `Σ₁ = Mᵀ`;
its time reversal has `Σ₁ = M`), `Δ𝒯_rev = 0` while
`Δ𝒯_obs(M) = Δ𝒯_obs(Mᵀ) = ½ log(55/58)`. -/
theorem prop_2b_nondecomposition :
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      fromBlocks !![3 / 5] !![3 / 10] !![-3 / 10] !![1 / 5]
    (1 - M * Mᵀ).PosDef ∧ (gammaF 1 Mᵀ).PosDef ∧
      deltaT 1 (symPart Mᵀ) = 0 ∧ deltaT 1 Mᵀ = (1 / 2 : ℝ) * Real.log (55 / 58) ∧
      deltaT 1 M = (1 / 2 : ℝ) * Real.log (55 / 58) := by
  sorry

end Prop2

/-! ### Proposition 3(b) -/

/-- Proposition 3(b): for `0 < m < K`, `f_m(α) = Σ_{k ≤ m} k^{-α} / Σ_{k ≤ K} k^{-α}` strictly
increases in `α`. -/
theorem prop_3b_fFrac_strictMono (K m : ℕ) (hm : 0 < m) (hmK : m < K) :
    StrictMono (fFrac K m) := by
  sorry

/-- Proposition 3(b): for `K ≥ 2`, `D_eff(α) = (Σ_k k^{-α})² / Σ_k k^{-2α}` strictly decreases on
`α ≥ 0`. -/
theorem prop_3b_dEff_strictAntiOn (K : ℕ) (hK : 2 ≤ K) : StrictAntiOn (dEff K) (Set.Ici 0) := by
  sorry

/-- Proposition 3(b), the printed derivatives: with the mean of `log k` under weights proportional to
`k^{−β}`, `k = 1, …, N` (`meanLogRank N β`), and `0 < m < K`: `(log f_m)'(α)` is the mean over `k ≤ K` minus the
mean over `k ≤ m`, both at `β = α`, and it is positive. `(log D_eff)'(α)` is twice the difference of the mean
at `β = 2α` (weights `λ_k²`) and the mean at `β = α`, and it is negative for `α > 0`. -/
theorem prop_3b_log_derivatives (K m : ℕ) (hm : 0 < m) (hmK : m < K) (α : ℝ) :
    let meanLogRank : ℕ → ℝ → ℝ := fun N β =>
      (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β) * Real.log k) / ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β)
    HasDerivAt (fun a => Real.log (fFrac K m a)) (meanLogRank K α - meanLogRank m α) α ∧
      0 < meanLogRank K α - meanLogRank m α ∧
      HasDerivAt (fun a => Real.log (dEff K a))
        (2 * (meanLogRank K (2 * α) - meanLogRank K α)) α ∧
      (0 < α → 2 * (meanLogRank K (2 * α) - meanLogRank K α) < 0) := by
  sorry

/-- Proposition 3(b): `D_eff'(0) = 0`, for every `K ≥ 1`. (For `K = 0` both sums are empty and `dEff` is the
constant `0` in Lean.) -/
theorem prop_3b_dEff_deriv_zero (K : ℕ) : HasDerivAt (dEff K) 0 0 := by
  sorry

/-- Proposition 3(b): for `K = 1`, `D_eff ≡ 1`. -/
theorem prop_3b_dEff_one (α : ℝ) : dEff 1 α = 1 := by
  sorry

/-- Proposition 3(b): no universal dissipation law follows from `α`. For antisymmetric `B`,
`γ > 0`, `D = γ Σ₀` and `Q = Σ₀^{1/2} B Σ₀^{1/2}` (with `S` a symmetric invertible square root of
`Σ₀`), the drift `A = (−D + Q) Σ₀⁻¹` satisfies the stationary Lyapunov equation, has rotational
matrix `Q`, and `Φ_OU = ‖B‖_F² / γ`, independent of the spectrum of `Σ₀`. -/
theorem prop_3b_no_universal_law {n : Type*} [Fintype n] [DecidableEq n]
    (B S : Matrix n n ℝ) (γ : ℝ) (hB : Bᵀ = -B) (hγ : 0 < γ) (hS : Sᵀ = S)
    (hSu : IsUnit S.det) :
    let S0 := S * S
    let Q := S * B * S
    let D := γ • S0
    let A := (-D + Q) * S0⁻¹
    A * S0 + S0 * Aᵀ = -(2 : ℝ) • D ∧ qDrift A S0 = Q ∧
      eprOU D S0 Q = (∑ i, ∑ j, B i j ^ 2) / γ := by
  sorry

/-! ### Proposition 3(c) -/

section Prop3c

variable {n Ω : Type*} [MeasurableSpace Ω]

/-- Proposition 3(c): for a zero-mean second-order stationary process whose autocovariance function
`R(τ) = E[x_t x_{t−τ}ᵀ]` is integrable (entry by entry) and for every real `ω`, the integrals that
define the cross-spectral density `S(ω) = ∫ R(τ) e^{−iωτ} dτ` converge absolutely and `S(ω) = S(ω)†`. -/
theorem prop_3c_hermitian (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ → Ω → n → ℝ)
    (hX : IsSecondOrderStationary μ X) (hint : ∀ i j, Integrable fun τ => autocov μ X τ i j) (w : ℝ) :
    (∀ i j, Integrable fun τ : ℝ =>
      (autocov μ X τ i j : ℂ) * Complex.exp (-(Complex.I * w * τ))) ∧
      (crossSpectrum (autocov μ X) w).IsHermitian := by
  sorry

/-- Proposition 3(c): for a zero-mean second-order stationary process whose autocovariance function
`R(τ) = E[x_t x_{t−τ}ᵀ]` is continuous and integrable (entry by entry), second-order reversal symmetry
holds if and only if `Im S(ω) = 0` for every real `ω`. -/
theorem prop_3c_reversal_iff (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ → Ω → n → ℝ)
    (hX : IsSecondOrderStationary μ X) (hint : ∀ i j, Integrable fun τ => autocov μ X τ i j)
    (hcont : ∀ i j, Continuous fun τ => autocov μ X τ i j) :
    IsSecondOrderReversible μ X ↔ ∀ w, imPart (crossSpectrum (autocov μ X) w) = 0 := by
  sorry

/-- Proposition 3(c), setting of the sum rule: a process with the second-order properties
`IsStationaryOU` of the stationary OU process, with `Σ₀ ≻ 0` and `D ≻ 0`, has autocovariance function `R(τ) = exp(τA) Σ₀` for `τ ≥ 0` and `R(τ) = Σ₀ exp(−τ Aᵀ)` for `τ < 0`. The process is stable: for some
`c > 0` the entries of `exp(tA)`, `t ≥ 0`, are bounded by `C e^{−ct}`. The entries of `R` are continuous
and integrable, so the integrals that define `S(ω)` converge absolutely. -/
theorem prop_3c_ou_autocov [Fintype n] [DecidableEq n] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → n → ℝ) (A D S0 : Matrix n n ℝ) (hX : IsStationaryOU μ X A D S0) (hS0 : S0.PosDef)
    (hD : D.PosDef) :
    autocov μ X = ouAutocov A S0 ∧
      (∃ C c : ℝ, 0 < c ∧ ∀ t, 0 ≤ t → ∀ i j,
        |NormedSpace.exp (t • A) i j| ≤ C * Real.exp (-c * t)) ∧
      ∀ i j, Continuous (fun τ => autocov μ X τ i j) ∧ Integrable fun τ => autocov μ X τ i j := by
  sorry

/-- Proposition 3(c), sum rule: for a process with the second-order properties `IsStationaryOU` of the
stationary OU process, with `Σ₀ ≻ 0` and `D ≻ 0`,
`∫₀^∞ ω ‖Im S(ω)‖_F dω < ∞` and `Q = −(1/π) ∫₀^∞ ω Im S(ω) dω`, where `Q = ½(A Σ₀ − Σ₀ Aᵀ)`. -/
theorem prop_3c_sum_rule [Fintype n] [DecidableEq n] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → n → ℝ) (A D S0 : Matrix n n ℝ) (hX : IsStationaryOU μ X A D S0) (hS0 : S0.PosDef)
    (hD : D.PosDef) :
    IntegrableOn (fun w => w * frobNorm (imPart (crossSpectrum (autocov μ X) w))) (Set.Ioi 0) ∧
      qDrift A S0 = -(1 / Real.pi) • Matrix.of fun i j =>
        ∫ w in Set.Ioi (0 : ℝ), w * imPart (crossSpectrum (autocov μ X) w) i j := by
  sorry

/-- Proposition 3(c), the setting is not empty: for all real matrices, at least one row, with `Σ₀ ≻ 0`,
`D ≻ 0` and `A Σ₀ + Σ₀ Aᵀ = −2D` there is a process on a probability space with the properties
`IsStationaryOU`. -/
theorem prop_3c_ou_exists {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (A D S0 : Matrix n n ℝ)
    (hS0 : S0.PosDef) (hD : D.PosDef) (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℝ → Ω → n → ℝ), IsStationaryOU μ X A D S0 := by
  sorry

/-- Proposition 3(c), sum rule at covariance level: the same two conclusions for the closed-form OU
autocovariance function `ouAutocov A Σ₀`, for all matrices with `Σ₀ ≻ 0`, `D ≻ 0` and
`A Σ₀ + Σ₀ Aᵀ = −2D`. -/
theorem prop_3c_sum_rule_cov [Fintype n] [DecidableEq n] (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef)
    (hD : D.PosDef) (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    IntegrableOn (fun w => w * frobNorm (imPart (crossSpectrum (ouAutocov A S0) w))) (Set.Ioi 0) ∧
      qDrift A S0 = -(1 / Real.pi) • Matrix.of fun i j =>
        ∫ w in Set.Ioi (0 : ℝ), w * imPart (crossSpectrum (ouAutocov A S0) w) i j := by
  sorry

end Prop3c

end SpikingTimeAsymmetry

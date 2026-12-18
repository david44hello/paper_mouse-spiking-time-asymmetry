-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Defs.Basic
public import SpikingTimeAsymmetry.Defs.Examples
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import SpikingTimeAsymmetry.Proofs.GaussianKL
public import SpikingTimeAsymmetry.Proofs.PairAlgebra
public import SpikingTimeAsymmetry.Proofs.Spectral
public import SpikingTimeAsymmetry.Proofs.BlockAlgebra
public import SpikingTimeAsymmetry.Proofs.Probability
public import SpikingTimeAsymmetry.Proofs.PeriodicPath
public import SpikingTimeAsymmetry.Proofs.Examples
public import SpikingTimeAsymmetry.Proofs.Mixture
public import SpikingTimeAsymmetry.Proofs.OrnsteinUhlenbeck
public import SpikingTimeAsymmetry.Proofs.FiniteLag

/-!
# Statements

One theorem per formalized claim of Section 2 (Mathematical Framework and Scope of Estimators):
selected mathematical results from Propositions 1, 2 and 3(b), the explicit counterexamples that
bound their scope, and the pair-law mixture counterexample from the setup. Definitions are in
`Defs/`. Every hypothesis of a theorem is stated explicitly in its type.
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix MeasureTheory ProbabilityTheory Filter Topology InformationTheory

section Prop1

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Section 2 setup -/

/-- Section 2 setup: `Γ_f ≻ 0` implies `Λ_p(τ) ≻ 0` (both summands are Schur complements of
positive definite pair covariances). -/
theorem setup_lambdaP_posDef (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    (lambdaP S0 St).PosDef :=
  setup_lambdaP_posDef_proof S0 St h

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
      |rotScore S0 (ouLagCov A S0 (1 / 2)) - 0.164575| < 5e-7 :=
  setup_finite_lag_example_proof

/-- Section 2: a moment-matched Gaussian divergence does not lower-bound the true pair divergence.
For `0 < ε < 1`, the pair law equal to the Gaussian `𝒩(0, Γ_f)` rescaled by `ε^{-1/2}` with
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
      ENNReal.ofReal (ε * pairAsym S0 St) :=
  setup_mixture_counterexample_proof S0 St h ε hε0 hε1

/-! ### Proposition 1(a) -/

/-- Proposition 1(a): `P² = I` and `det Γ_b = det(P Γ_f P) = det Γ_f`. -/
theorem prop_1a_det (G : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (swapP : Matrix (n ⊕ n) (n ⊕ n) ℝ) * swapP = 1 ∧ (gammaB G).det = G.det :=
  prop_1a_det_proof G

/-- Proposition 1(a), Eq. (1): `½ Tr(Γ_b⁻¹ Γ_f − I) = ½ Tr(Γ_b⁻¹ (Γ_f − Γ_b))`. -/
theorem prop_1a_trace_form (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    pairAsym S0 St =
      (1 / 2 : ℝ) * ((gammaB (gammaF S0 St))⁻¹ * (gammaF S0 St - gammaB (gammaF S0 St))).trace :=
  prop_1a_trace_form_proof S0 St h

/-- Proposition 1(a), Eq. (1): the closed-form Gaussian divergence `KL(p_f ‖ p_b)` equals
`𝒜_τ = ½ Tr(Γ_b⁻¹ Γ_f − I)`, because `det Γ_b = det Γ_f` removes the log-determinant term. -/
theorem prop_1a_gaussKL (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    gaussKL (gammaF S0 St) (gammaB (gammaF S0 St)) = pairAsym S0 St :=
  prop_1a_gaussKL_proof S0 St h

/-- Proposition 1(a), Eq. (1): `𝒜_τ ≥ 0`. -/
theorem prop_1a_nonneg (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    0 ≤ pairAsym S0 St :=
  prop_1a_nonneg_proof S0 St h

/-- Proposition 1(a): `𝒜_τ = 0 ⟺ Q_τ = 0`. -/
theorem prop_1a_eq_zero_iff (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    pairAsym S0 St = 0 ↔ antiPart St = 0 :=
  prop_1a_eq_zero_iff_proof S0 St h

/-- Proposition 1(a), standard Gaussian Kullback–Leibler form: for centered nondegenerate Gaussian
measures on `ℝ^ι`, `KL(𝒩(0, S1) ‖ 𝒩(0, S2)) = ½[Tr(S2⁻¹ S1) − dim + log(det S2 / det S1)]` (nats). -/
theorem prop_1a_gaussian_klDiv {ι : Type*} [Fintype ι] [DecidableEq ι] (S1 S2 : Matrix ι ι ℝ)
    (h1 : S1.PosDef) (h2 : S2.PosDef) :
    klDiv (multivariateGaussian 0 S1) (multivariateGaussian 0 S2) =
      ENNReal.ofReal (gaussKL S1 S2) :=
  gaussianKL_closedForm S1 S2 h1 h2

/-- Proposition 1(a), Eq. (1), as a Kullback–Leibler divergence of Gaussian measures:
`KL(𝒩(0, Γ_f) ‖ 𝒩(0, Γ_b)) = 𝒜_τ`. -/
theorem prop_1a_klDiv (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    klDiv (multivariateGaussian 0 (gammaF S0 St)) (multivariateGaussian 0 (gammaB (gammaF S0 St))) =
      ENNReal.ofReal (pairAsym S0 St) :=
  prop_1a_klDiv_proof S0 St h

/-! ### Proposition 1(b) -/

/-- Proposition 1(b): if `A Σ₀ + Σ₀ Aᵀ = −2D` (stationary Lyapunov equation) and `Σ₀ ≻ 0`,
then `A = (−D + Q) Σ₀⁻¹` with `Q = ½(A Σ₀ − Σ₀ Aᵀ)`. -/
theorem prop_1b_drift (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    A = (-D + qDrift A S0) * S0⁻¹ :=
  prop_1b_drift_proof A D S0 hS0 hLyap

/-- Proposition 1(b), Eq. (2), last equality: `Tr(D⁻¹ Q Σ₀⁻¹ Qᵀ) = ‖D^{-1/2} Q Σ₀^{-1/2}‖_F²`,
for symmetric invertible square roots `R` of `D` and `S` of `Σ₀`. -/
theorem prop_1b_frobenius (D S0 Q R S : Matrix n n ℝ) (hR : Rᵀ = R) (hS : Sᵀ = S)
    (hRR : R * R = D) (hSS : S * S = S0) (hRu : IsUnit R.det) (hSu : IsUnit S.det) :
    eprOU D S0 Q = ∑ i, ∑ j, ((R⁻¹ * Q * S⁻¹) i j) ^ 2 :=
  prop_1b_frobenius_proof D S0 Q R S hR hS hRR hSS hRu hSu

/-- Proposition 1(b), Eq. (2): for the stationary OU process (`Σ₀ ≻ 0`, `D ≻ 0`,
`A Σ₀ + Σ₀ Aᵀ = −2D`, lag covariance `Σ_τ = Σ₀ exp(τ Aᵀ)`), `lim_{τ→0⁺} 𝒬_τ / τ = Φ_OU`. -/
theorem prop_1b_limit_rotScore (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    Tendsto (fun τ : ℝ => rotScore S0 (ouLagCov A S0 τ) / τ) (𝓝[>] 0)
      (𝓝 (eprOU D S0 (qDrift A S0))) :=
  prop_1b_limit_rotScore_proof A D S0 hS0 hD hLyap

/-- Proposition 1(b), Eq. (2): for the stationary OU process, `lim_{τ→0⁺} 𝒜_τ / τ = Φ_OU`. -/
theorem prop_1b_limit_pairAsym (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    Tendsto (fun τ : ℝ => pairAsym S0 (ouLagCov A S0 τ) / τ) (𝓝[>] 0)
      (𝓝 (eprOU D S0 (qDrift A S0))) :=
  prop_1b_limit_pairAsym_proof A D S0 hS0 hD hLyap

/-! ### Proposition 1(c) -/

/-- Proposition 1(c): `M = (P G P)⁻¹ − G⁻¹` is `P`-odd, `P M P = −M`, and hence
`Tr(M H) = 0` for every swap-invariant `H = P H P`. -/
theorem prop_1c_parity (G H : Matrix (n ⊕ n) (n ⊕ n) ℝ) (hG : IsUnit G.det)
    (hH : gammaB H = H) :
    gammaB (mOdd G) = -mOdd G ∧ (mOdd G * H).trace = 0 :=
  prop_1c_parity_proof G H hG hH

/-- Proposition 1(c): for strictly independent halves whose fitted pair covariances `Γ̂^(A)`,
`Γ̂^(B)` and `P`-odd matrices `M^(A)`, `M^(B)` are integrable and whose expected fitted
estimators are swap-invariant, `E[cv-LLR_{A,B}(τ)] = 0` in finite samples. -/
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
    ∫ ω, cvLLR (GA ω) (GB ω) ∂μ = 0 :=
  prop_1c_expectation_proof μ GA GB hGA hGB hind hintA hintB hintMA hintMB hswapA hswapB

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
      cvLLR (trialFit (periodicTrial a)) (trialFit (periodicTrial b)) = 1 / 5 :=
  prop_1c_counterexample_i_proof

/-- Proposition 1(c), Counterexample (ii): subtracting the pooled mean of two trials forces
`r₁ = −r₂`; when both halves therefore share one fitted pair covariance `Γ_f ≻ 0`, the split-half
log-likelihood ratio collapses to the plug-in divergence `𝒜_τ ≥ 0`. -/
theorem prop_1c_counterexample_ii {V : Type*} [AddCommGroup V] [Module ℝ V] (r1 r2 : V)
    (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    r1 - (1 / 2 : ℝ) • (r1 + r2) = -(r2 - (1 / 2 : ℝ) • (r1 + r2)) ∧
    cvLLR (gammaF S0 St) (gammaF S0 St) = pairAsym S0 St ∧ 0 ≤ pairAsym S0 St :=
  prop_1c_counterexample_ii_proof r1 r2 S0 St h

end Prop1

/-! ### Proposition 1(d) -/

/-- Proposition 1(d): joint independence of the neuron-indexed trial-trajectory arrays together
with within-condition trial exchangeability of each array is a sufficient model for invariance
of the trial-by-neuron array under independent within-condition whole-trajectory permutations. -/
theorem prop_1d_sufficient {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (R : ι → Ω → β) (hR : ∀ i, Measurable (R i))
    (hind : iIndepFun R μ) (σ : ι → β → β) (hσ : ∀ i, Measurable (σ i))
    (hexch : ∀ i, μ.map (fun ω => σ i (R i ω)) = μ.map (R i)) :
    μ.map (fun ω i => σ i (R i ω)) = μ.map (fun ω i => R i ω) :=
  prop_1d_sufficient_proof μ R hR hind σ hσ hexch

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
      ((Finset.univ.filter fun ω => Y ω 1 = X ω 1).card : ℚ) / 4) / 2 = 3 / 4 :=
  prop_1d_bits_proof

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
      pairAsym (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 0 :=
  prop_1d_pointwise_counterexample_proof

/-- Proposition 1(d): under the array-level product model, cross-neuron lag covariance vanishes:
for independent trajectories `X`, `Y` and any times `s`, `t`, `Cov(X_s, Y_t) = 0`. -/
theorem prop_1d_product_cov {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω → T → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y μ) (s t : T) (hXs : Integrable (fun ω => X ω s) μ)
    (hYt : Integrable (fun ω => Y ω t) μ) :
    ∫ ω, (X ω s - ∫ ω', X ω' s ∂μ) * (Y ω t - ∫ ω', Y ω' t ∂μ) ∂μ = 0 :=
  prop_1d_product_cov_proof μ X Y hX hY hind s t hXs hYt

/-- Proposition 1(d): permuting one neuron's intact trial trajectories preserves its trial
multiset, its PSTH, and its trial-summed products at every pair of times (variance envelope
and autocorrelation). -/
theorem prop_1d_pointwise_preserved {N T : Type*} [Fintype N] (r : N → T → ℝ)
    (π : Equiv.Perm N) (s t : T) :
    Multiset.map (fun i => r (π i)) Finset.univ.val = Multiset.map r Finset.univ.val ∧
    ∑ i, r (π i) t = ∑ i, r i t ∧ ∑ i, r (π i) s * r (π i) t = ∑ i, r i s * r i t :=
  prop_1d_pointwise_preserved_proof r π s t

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
    μ.map (fun ω => (X ω, σ (Y ω))) = μ.map (fun ω => (X ω, Y ω)) :=
  prop_2a_sufficient_proof μ X Y hX hY hind σ hσ hexch

/-- Proposition 2(a): under a product pair law (block-diagonal lag-0 and lag-`τ` covariances of
`Z = (X, Y)`), the population Gaussian pair divergence is additive,
`𝒜_τ(X, Y) = 𝒜_τ(X) + 𝒜_τ(Y)`, i.e. `Δ𝒜_inter = 0`. -/
theorem prop_2a_additive (S0X StX : Matrix m m ℝ) (S0Y StY : Matrix n n ℝ)
    (hX : (gammaF S0X StX).PosDef) (hY : (gammaF S0Y StY).PosDef) :
    pairAsym (fromBlocks S0X 0 0 S0Y) (fromBlocks StX 0 0 StY) =
      pairAsym S0X StX + pairAsym S0Y StY :=
  prop_2a_additive_proof S0X StX S0Y StY hX hY

/-! ### Proposition 2(b) -/

/-- Proposition 2(b): under detailed balance (`Σ_τ = Σ_τᵀ`) the cross-block antisymmetric lag
covariance vanishes, `Q_XY(τ) = 0`. -/
theorem prop_2b_qXY_zero (St : Matrix (m ⊕ n) (m ⊕ n) ℝ) (h : Stᵀ = St) : qXY St = 0 :=
  prop_2b_qXY_zero_proof St h

/-- Proposition 2(b): `Δ𝒯` is strictly antisymmetric, `Δ𝒯_{Y→X} = −Δ𝒯_{X→Y}`. -/
theorem prop_2b_deltaT_antisymm (S0 St : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    deltaT (swapXY S0) (swapXY St) = -deltaT S0 St :=
  prop_2b_deltaT_antisymm_proof S0 St

/-- Proposition 2(b): `Δ𝒯` can be nonzero under exact detailed balance. For the stationary
reversible Gaussian VAR(1) with `Σ₀ = I₂`, symmetric `M = [[0.6, 0.3], [0.3, 0.2]]` and innovation
covariance `I − M² ≻ 0`, the lag covariance `Σ₁ = Mᵀ` has `Q₁ = 0`, yet
`Δ𝒯_{1→2} = ½ log(55/58) ≈ −0.02655` nats. -/
theorem prop_2b_reversible_var :
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      fromBlocks !![3 / 5] !![3 / 10] !![3 / 10] !![1 / 5]
    (1 - M * Mᵀ).PosDef ∧ (gammaF 1 Mᵀ).PosDef ∧ antiPart Mᵀ = 0 ∧
      deltaT 1 Mᵀ = (1 / 2 : ℝ) * Real.log (55 / 58) ∧ |deltaT 1 Mᵀ - (-0.02655)| < 1e-5 :=
  prop_2b_reversible_var_proof

/-- Proposition 2(b): `Γ_rev = ½(Γ_f + P Γ_f P)` is positive definite whenever `Γ_f` is, has
`Q_τ ≡ 0`, preserves the lag-zero covariance, and replaces the lag block by its symmetric part. -/
theorem prop_2b_gammaRev (S0 St : Matrix (m ⊕ n) (m ⊕ n) ℝ) (h : (gammaF S0 St).PosDef) :
    gammaRev (gammaF S0 St) = gammaF S0 (symPart St) ∧ (gammaRev (gammaF S0 St)).PosDef ∧
      antiPart (symPart St) = 0 :=
  prop_2b_gammaRev_proof S0 St h

/-- Proposition 2(b): `Γ_rev` preserves the symmetric parts of the within-region lag blocks and
the `XY` block `½(E[X_t Y_{t+τ}ᵀ] + E[X_{t+τ} Y_tᵀ])` of the symmetric part of the full lag
matrix, also when `dim X ≠ dim Y`. -/
theorem prop_2b_gammaRev_blocks (St : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    (symPart St).toBlocks₁₁ = symPart St.toBlocks₁₁ ∧
    (symPart St).toBlocks₂₂ = symPart St.toBlocks₂₂ ∧
    (symPart St).toBlocks₁₂ = (1 / 2 : ℝ) • (St.toBlocks₁₂ + St.toBlocks₂₁ᵀ) :=
  prop_2b_gammaRev_blocks_proof St

/-- Proposition 2(b): symmetrization zeroes antisymmetric within-region lag blocks. For the
stationary 4D Gaussian VAR with `Σ₀ = I₄`, within-`X` lag block `[[0, 0.4], [−0.4, 0]]` and all
other lag blocks zero, `Γ_f ≻ 0`, `I_self(X) = −log 0.84 ≈ 0.17435` nats, and after symmetrization
the within-`X` lag block is `0` and `I_self(X) = 0`. -/
theorem prop_2b_isSelf_example :
    let St : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks !![0, 2 / 5; -2 / 5, 0] 0 0 0
    (gammaF 1 St).PosDef ∧ iSelf 1 St = -Real.log (21 / 25) ∧
      |iSelf 1 St - 0.17435| < 1e-5 ∧ (symPart St).toBlocks₁₁ = 0 ∧ iSelf 1 (symPart St) = 0 :=
  prop_2b_isSelf_example_proof

/-- Proposition 2(b): `Δ𝒯_obs − Δ𝒯_rev` is not an identified time-odd decomposition. For the
stationary VAR(1) with `Σ₀ = I₂` and `M = [[0.6, 0.3], [−0.3, 0.2]]` (lag covariance `Σ₁ = Mᵀ`;
its time reversal has `Σ₁ = M`), `Δ𝒯_rev = 0` while
`Δ𝒯_obs(M) = Δ𝒯_obs(Mᵀ) = ½ log(55/58)`. -/
theorem prop_2b_nondecomposition :
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      fromBlocks !![3 / 5] !![3 / 10] !![-3 / 10] !![1 / 5]
    (1 - M * Mᵀ).PosDef ∧ (gammaF 1 Mᵀ).PosDef ∧
      deltaT 1 (symPart Mᵀ) = 0 ∧ deltaT 1 Mᵀ = (1 / 2 : ℝ) * Real.log (55 / 58) ∧
      deltaT 1 M = (1 / 2 : ℝ) * Real.log (55 / 58) :=
  prop_2b_nondecomposition_proof

end Prop2

/-! ### Proposition 3(b) -/

/-- Proposition 3(b): for `0 < m < K`, `f_m(α) = Σ_{k ≤ m} k^{-α} / Σ_{k ≤ K} k^{-α}` strictly
increases in `α`. -/
theorem prop_3b_fFrac_strictMono (K m : ℕ) (hm : 0 < m) (hmK : m < K) :
    StrictMono (fFrac K m) :=
  prop_3b_fFrac_strictMono_proof K m hm hmK

/-- Proposition 3(b): for `K ≥ 2`, `D_eff(α) = (Σ_k k^{-α})² / Σ_k k^{-2α}` strictly decreases on
`α ≥ 0`. -/
theorem prop_3b_dEff_strictAntiOn (K : ℕ) (hK : 2 ≤ K) : StrictAntiOn (dEff K) (Set.Ici 0) :=
  prop_3b_dEff_strictAntiOn_proof K hK

/-- Proposition 3(b): `D_eff'(0) = 0`. -/
theorem prop_3b_dEff_deriv_zero (K : ℕ) : HasDerivAt (dEff K) 0 0 :=
  prop_3b_dEff_deriv_zero_proof K

/-- Proposition 3(b): for `K = 1`, `D_eff ≡ 1`. -/
theorem prop_3b_dEff_one (α : ℝ) : dEff 1 α = 1 :=
  prop_3b_dEff_one_proof α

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
      eprOU D S0 Q = (∑ i, ∑ j, B i j ^ 2) / γ :=
  prop_3b_no_universal_law_proof B S γ hB hγ hS hSu

end SpikingTimeAsymmetry

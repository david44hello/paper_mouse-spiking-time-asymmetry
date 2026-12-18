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

/-!
# Comparator Challenge Statements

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

theorem setup_lambdaP_posDef (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    (lambdaP S0 St).PosDef := by
  sorry

theorem setup_finite_lag_example :
    let S0 : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 1]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := (-D + J) * S0⁻¹
    A * S0 + S0 * Aᵀ = -(2 : ℝ) • D ∧ (gammaF S0 (ouLagCov A S0 (1 / 2))).PosDef ∧
      |pairAsym S0 (ouLagCov A S0 (1 / 2)) - 0.201929| < 5e-7 ∧
      |rotScore S0 (ouLagCov A S0 (1 / 2)) - 0.164575| < 5e-7 := by
  sorry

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

/-! ### Proposition 1(a) -/

theorem prop_1a_det (G : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (swapP : Matrix (n ⊕ n) (n ⊕ n) ℝ) * swapP = 1 ∧ (gammaB G).det = G.det := by
  sorry

theorem prop_1a_trace_form (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    pairAsym S0 St =
      (1 / 2 : ℝ) * ((gammaB (gammaF S0 St))⁻¹ * (gammaF S0 St - gammaB (gammaF S0 St))).trace := by
  sorry

theorem prop_1a_gaussKL (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    gaussKL (gammaF S0 St) (gammaB (gammaF S0 St)) = pairAsym S0 St := by
  sorry

theorem prop_1a_nonneg (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    0 ≤ pairAsym S0 St := by
  sorry

theorem prop_1a_eq_zero_iff (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    pairAsym S0 St = 0 ↔ antiPart St = 0 := by
  sorry

theorem prop_1a_gaussian_klDiv {ι : Type*} [Fintype ι] [DecidableEq ι] (S1 S2 : Matrix ι ι ℝ)
    (h1 : S1.PosDef) (h2 : S2.PosDef) :
    klDiv (multivariateGaussian 0 S1) (multivariateGaussian 0 S2) =
      ENNReal.ofReal (gaussKL S1 S2) := by
  sorry

theorem prop_1a_klDiv (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    klDiv (multivariateGaussian 0 (gammaF S0 St)) (multivariateGaussian 0 (gammaB (gammaF S0 St))) =
      ENNReal.ofReal (pairAsym S0 St) := by
  sorry

/-! ### Proposition 1(b) -/

theorem prop_1b_drift (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    A = (-D + qDrift A S0) * S0⁻¹ := by
  sorry

theorem prop_1b_frobenius (D S0 Q R S : Matrix n n ℝ) (hR : Rᵀ = R) (hS : Sᵀ = S)
    (hRR : R * R = D) (hSS : S * S = S0) (hRu : IsUnit R.det) (hSu : IsUnit S.det) :
    eprOU D S0 Q = ∑ i, ∑ j, ((R⁻¹ * Q * S⁻¹) i j) ^ 2 := by
  sorry

theorem prop_1b_limit_rotScore (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    Tendsto (fun τ : ℝ => rotScore S0 (ouLagCov A S0 τ) / τ) (𝓝[>] 0)
      (𝓝 (eprOU D S0 (qDrift A S0))) := by
  sorry

theorem prop_1b_limit_pairAsym (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    Tendsto (fun τ : ℝ => pairAsym S0 (ouLagCov A S0 τ) / τ) (𝓝[>] 0)
      (𝓝 (eprOU D S0 (qDrift A S0))) := by
  sorry

/-! ### Proposition 1(c) -/

theorem prop_1c_parity (G H : Matrix (n ⊕ n) (n ⊕ n) ℝ) (hG : IsUnit G.det)
    (hH : gammaB H = H) :
    gammaB (mOdd G) = -mOdd G ∧ (mOdd G * H).trace = 0 := by
  sorry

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

theorem prop_1c_counterexample_i :
    (∀ g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ,
      ∑ k : Fin 8, g (cycleState k.val) (cycleState (k.val + 1)) =
        ∑ k : Fin 8, g (cycleState (k.val + 1)) (cycleState k.val)) ∧
    (∀ ph : Fin 8, (trialFit (periodicTrial ph)).PosDef) ∧
    (1 / 64 : ℝ) * ∑ a : Fin 8, ∑ b : Fin 8,
      cvLLR (trialFit (periodicTrial a)) (trialFit (periodicTrial b)) = 1 / 5 := by
  sorry

theorem prop_1c_counterexample_ii {V : Type*} [AddCommGroup V] [Module ℝ V] (r1 r2 : V)
    (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    r1 - (1 / 2 : ℝ) • (r1 + r2) = -(r2 - (1 / 2 : ℝ) • (r1 + r2)) ∧
    cvLLR (gammaF S0 St) (gammaF S0 St) = pairAsym S0 St ∧ 0 ≤ pairAsym S0 St := by
  sorry

end Prop1

/-! ### Proposition 1(d) -/

theorem prop_1d_sufficient {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (R : ι → Ω → β) (hR : ∀ i, Measurable (R i))
    (hind : iIndepFun R μ) (σ : ι → β → β) (hσ : ∀ i, Measurable (σ i))
    (hexch : ∀ i, μ.map (fun ω => σ i (R i ω)) = μ.map (R i)) :
    μ.map (fun ω i => σ i (R i ω)) = μ.map (fun ω i => R i ω) := by
  sorry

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

theorem prop_1d_pointwise_counterexample :
    let C : Matrix (Fin 2 ⊕ Fin 2) (Fin 4) ℝ :=
      Matrix.fromRows !![1, 0, 0, 0; 0, 1, 0, 0]
        !![0, 1 / 2, Real.sqrt 3 / 2, 0; -1 / 2, 0, 0, Real.sqrt 3 / 2]
    let S1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1 / 2; 1 / 2, 0]
    C * Cᵀ = gammaF 1 S1 ∧ (gammaF 1 S1).PosDef ∧ pairAsym 1 S1 = 4 / 3 ∧
      pairAsym (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 0 := by
  sorry

theorem prop_1d_product_cov {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω → T → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y μ) (s t : T) (hXs : Integrable (fun ω => X ω s) μ)
    (hYt : Integrable (fun ω => Y ω t) μ) :
    ∫ ω, (X ω s - ∫ ω', X ω' s ∂μ) * (Y ω t - ∫ ω', Y ω' t ∂μ) ∂μ = 0 := by
  sorry

theorem prop_1d_pointwise_preserved {N T : Type*} [Fintype N] (r : N → T → ℝ)
    (π : Equiv.Perm N) (s t : T) :
    Multiset.map (fun i => r (π i)) Finset.univ.val = Multiset.map r Finset.univ.val ∧
    ∑ i, r (π i) t = ∑ i, r i t ∧ ∑ i, r (π i) s * r (π i) t = ∑ i, r i s * r i t := by
  sorry

/-! ### Proposition 2(a) -/

section Prop2

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem prop_2a_sufficient {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → α) (Y : Ω → β)
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ) (σ : β → β)
    (hσ : Measurable σ) (hexch : μ.map (fun ω => σ (Y ω)) = μ.map Y) :
    μ.map (fun ω => (X ω, σ (Y ω))) = μ.map (fun ω => (X ω, Y ω)) := by
  sorry

theorem prop_2a_additive (S0X StX : Matrix m m ℝ) (S0Y StY : Matrix n n ℝ)
    (hX : (gammaF S0X StX).PosDef) (hY : (gammaF S0Y StY).PosDef) :
    pairAsym (fromBlocks S0X 0 0 S0Y) (fromBlocks StX 0 0 StY) =
      pairAsym S0X StX + pairAsym S0Y StY := by
  sorry

/-! ### Proposition 2(b) -/

theorem prop_2b_qXY_zero (St : Matrix (m ⊕ n) (m ⊕ n) ℝ) (h : Stᵀ = St) : qXY St = 0 := by
  sorry

theorem prop_2b_deltaT_antisymm (S0 St : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    deltaT (swapXY S0) (swapXY St) = -deltaT S0 St := by
  sorry

theorem prop_2b_reversible_var :
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      fromBlocks !![3 / 5] !![3 / 10] !![3 / 10] !![1 / 5]
    (1 - M * Mᵀ).PosDef ∧ (gammaF 1 Mᵀ).PosDef ∧ antiPart Mᵀ = 0 ∧
      deltaT 1 Mᵀ = (1 / 2 : ℝ) * Real.log (55 / 58) ∧ |deltaT 1 Mᵀ - (-0.02655)| < 1e-5 := by
  sorry

theorem prop_2b_gammaRev (S0 St : Matrix (m ⊕ n) (m ⊕ n) ℝ) (h : (gammaF S0 St).PosDef) :
    gammaRev (gammaF S0 St) = gammaF S0 (symPart St) ∧ (gammaRev (gammaF S0 St)).PosDef ∧
      antiPart (symPart St) = 0 := by
  sorry

theorem prop_2b_gammaRev_blocks (St : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    (symPart St).toBlocks₁₁ = symPart St.toBlocks₁₁ ∧
    (symPart St).toBlocks₂₂ = symPart St.toBlocks₂₂ ∧
    (symPart St).toBlocks₁₂ = (1 / 2 : ℝ) • (St.toBlocks₁₂ + St.toBlocks₂₁ᵀ) := by
  sorry

theorem prop_2b_isSelf_example :
    let St : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks !![0, 2 / 5; -2 / 5, 0] 0 0 0
    (gammaF 1 St).PosDef ∧ iSelf 1 St = -Real.log (21 / 25) ∧
      |iSelf 1 St - 0.17435| < 1e-5 ∧ (symPart St).toBlocks₁₁ = 0 ∧ iSelf 1 (symPart St) = 0 := by
  sorry

theorem prop_2b_nondecomposition :
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      fromBlocks !![3 / 5] !![3 / 10] !![-3 / 10] !![1 / 5]
    (1 - M * Mᵀ).PosDef ∧ (gammaF 1 Mᵀ).PosDef ∧
      deltaT 1 (symPart Mᵀ) = 0 ∧ deltaT 1 Mᵀ = (1 / 2 : ℝ) * Real.log (55 / 58) ∧
      deltaT 1 M = (1 / 2 : ℝ) * Real.log (55 / 58) := by
  sorry

end Prop2

/-! ### Proposition 3(b) -/

theorem prop_3b_fFrac_strictMono (K m : ℕ) (hm : 0 < m) (hmK : m < K) :
    StrictMono (fFrac K m) := by
  sorry

theorem prop_3b_dEff_strictAntiOn (K : ℕ) (hK : 2 ≤ K) : StrictAntiOn (dEff K) (Set.Ici 0) := by
  sorry

theorem prop_3b_dEff_deriv_zero (K : ℕ) : HasDerivAt (dEff K) 0 0 := by
  sorry

theorem prop_3b_dEff_one (α : ℝ) : dEff 1 α = 1 := by
  sorry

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

end SpikingTimeAsymmetry

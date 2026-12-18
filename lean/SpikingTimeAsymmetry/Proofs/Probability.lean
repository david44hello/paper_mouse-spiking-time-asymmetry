-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Defs.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Probabilistic statements

* Permuting the trials of one neuron preserves the trial multiset, the trial sum and the
  trial-summed products at every pair of times.
* A four-outcome example with two fair bits showing that within-trial independence and trial
  exchangeability do not imply invariance under trial permutation of one array.
* Independent trajectories have vanishing cross covariance at every pair of times.
* Joint independence plus exchangeability of each array is sufficient for invariance of the
  joint law under independent permutations (two arrays, and finitely many arrays).
* For independent halves with swap-invariant expected fitted covariances, the expected split-half
  log-likelihood ratio vanishes.
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix MeasureTheory ProbabilityTheory

/-! ### Deterministic block-swap algebra -/

section SwapAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The block swap is an involution, `P P = I`. -/
theorem probability_swapP_mul_self : (swapP : Matrix (n ⊕ n) (n ⊕ n) ℝ) * swapP = 1 := by
  simp [swapP, fromBlocks_multiply, fromBlocks_one]

/-- `P (P X) = X`. -/
theorem probability_swapP_mul_swapP_mul (X : Matrix (n ⊕ n) (n ⊕ n) ℝ) : swapP * (swapP * X) = X := by
  rw [← Matrix.mul_assoc, probability_swapP_mul_self, Matrix.one_mul]

/-- The block swap is its own inverse. -/
theorem probability_swapP_inv : (swapP : Matrix (n ⊕ n) (n ⊕ n) ℝ)⁻¹ = swapP :=
  Matrix.inv_eq_left_inv probability_swapP_mul_self

/-- Entries of `P G P`: both indices are swapped. -/
theorem probability_gammaB_apply (G : Matrix (n ⊕ n) (n ⊕ n) ℝ) (i j : n ⊕ n) :
    gammaB G i j = G i.swap j.swap := by
  rcases i with i | i <;> rcases j with j | j <;>
    simp [gammaB, swapP, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- `M = (P G P)⁻¹ − G⁻¹` is `P`-odd for every `G` (no invertibility needed). -/
theorem probability_gammaB_mOdd (G : Matrix (n ⊕ n) (n ⊕ n) ℝ) : gammaB (mOdd G) = -mOdd G := by
  simp only [mOdd, gammaB, Matrix.mul_inv_rev, probability_swapP_inv]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, probability_swapP_mul_swapP_mul,
    probability_swapP_mul_self, Matrix.mul_one]
  abel

/-- The trace of a product of a `P`-odd and a `P`-even matrix vanishes. -/
theorem probability_trace_odd_mul_even (M H : Matrix (n ⊕ n) (n ⊕ n) ℝ) (hM : gammaB M = -M)
    (hH : gammaB H = H) : (M * H).trace = 0 := by
  have h1 : (gammaB M * gammaB H).trace = (M * H).trace := by
    simp only [gammaB, Matrix.mul_assoc, probability_swapP_mul_swapP_mul]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc, probability_swapP_mul_self, Matrix.mul_one]
  rw [hM, hH, Matrix.neg_mul, Matrix.trace_neg] at h1
  linarith

omit [DecidableEq n] in
/-- The trace of a product as a double sum of entries. -/
theorem probability_trace_mul_eq_sum (M H : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (M * H).trace = ∑ i, ∑ j, M i j * H j i := by
  simp [Matrix.trace, Matrix.mul_apply]

end SwapAlgebra

/-! ### Measurability of the matrix inverse and of `mOdd` -/

section Measurability

/-- Matrix inversion `A ↦ A⁻¹ = (det A)⁻¹ • adj A` is measurable. -/
theorem probability_measurable_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun A : Matrix ι ι ℝ => A⁻¹) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact (continuous_id.matrix_det.measurable.inv).mul
    (continuous_id.matrix_adjugate.measurable.eval_matrix)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `G ↦ P G P` is measurable. -/
theorem probability_measurable_gammaB :
    Measurable (fun G : Matrix (n ⊕ n) (n ⊕ n) ℝ => gammaB G) :=
  ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable

/-- Every entry of `mOdd` is a measurable function of the matrix. -/
theorem probability_measurable_mOdd_apply (i j : n ⊕ n) :
    Measurable (fun G : Matrix (n ⊕ n) (n ⊕ n) ℝ => mOdd G i j) := by
  simp only [mOdd, Matrix.sub_apply]
  exact ((probability_measurable_inv.comp probability_measurable_gammaB).eval_matrix).sub
    probability_measurable_inv.eval_matrix

end Measurability

/-! ### Proposition 1(c): expectation of the split-half statistic -/

section Expectation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For independent `G`, `H` with integrable entries of `mOdd G` and `H`, the expected trace
`E[Tr(mOdd G · H)]` equals `Tr(E[mOdd G] · E[H])`, and the integrand is integrable. -/
theorem probability_integral_trace_mOdd_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G H : Ω → Matrix (n ⊕ n) (n ⊕ n) ℝ) (hind : IndepFun G H μ)
    (hintH : ∀ i j, Integrable (fun ω => H ω i j) μ)
    (hintM : ∀ i j, Integrable (fun ω => mOdd (G ω) i j) μ) :
    Integrable (fun ω => (mOdd (G ω) * H ω).trace) μ ∧
    ∫ ω, (mOdd (G ω) * H ω).trace ∂μ =
      ((Matrix.of fun i j => ∫ ω, mOdd (G ω) i j ∂μ) * Matrix.of fun i j => ∫ ω, H ω i j ∂μ).trace := by
  have hpair : ∀ i j, IndepFun (fun ω => mOdd (G ω) i j) (fun ω => H ω j i) μ := fun i j =>
    hind.comp (probability_measurable_mOdd_apply i j) (Matrix.measurable_apply (i := j) (j := i))
  have hint : ∀ i j, Integrable (fun ω => mOdd (G ω) i j * H ω j i) μ := fun i j =>
    (hpair i j).integrable_mul (hintM i j) (hintH j i)
  have hval : ∀ i j, ∫ ω, mOdd (G ω) i j * H ω j i ∂μ =
      (∫ ω, mOdd (G ω) i j ∂μ) * ∫ ω, H ω j i ∂μ := fun i j =>
    (hpair i j).integral_fun_mul_eq_mul_integral (hintM i j).aestronglyMeasurable
      (hintH j i).aestronglyMeasurable
  simp only [probability_trace_mul_eq_sum, Matrix.of_apply]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  exact Finset.sum_congr rfl fun j _ => hval i j

/-- The expected `P`-odd matrix is `P`-odd. -/
theorem probability_gammaB_expect_mOdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G : Ω → Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    gammaB (Matrix.of fun i j => ∫ ω, mOdd (G ω) i j ∂μ) =
      -Matrix.of fun i j => ∫ ω, mOdd (G ω) i j ∂μ := by
  ext i j
  rw [probability_gammaB_apply]
  simp only [Matrix.of_apply, Matrix.neg_apply]
  rw [← integral_neg]
  congr 1
  funext ω
  have h := congrArg (fun M => M i j) (probability_gammaB_mOdd (G ω))
  simp only [probability_gammaB_apply, Matrix.neg_apply] at h
  exact h

/-- One half of the split-half statistic has expectation zero. -/
theorem probability_integral_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G H : Ω → Matrix (n ⊕ n) (n ⊕ n) ℝ) (hind : IndepFun G H μ)
    (hintH : ∀ i j, Integrable (fun ω => H ω i j) μ)
    (hintM : ∀ i j, Integrable (fun ω => mOdd (G ω) i j) μ)
    (hswap : gammaB (Matrix.of fun i j => ∫ ω, H ω i j ∂μ) =
      Matrix.of fun i j => ∫ ω, H ω i j ∂μ) :
    Integrable (fun ω => (mOdd (G ω) * H ω).trace) μ ∧
    ∫ ω, (mOdd (G ω) * H ω).trace ∂μ = 0 := by
  obtain ⟨hint, hval⟩ := probability_integral_trace_mOdd_mul G H hind hintH hintM
  exact ⟨hint, hval.trans (probability_trace_odd_mul_even _ _ (probability_gammaB_expect_mOdd G) hswap)⟩

/-- For independent halves with integrable fitted covariances and integrable `P`-odd matrices,
and swap-invariant expected fitted covariances, the expected split-half log-likelihood ratio
is zero. -/
theorem prop_1c_expectation_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (GA GB : Ω → Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (_hGA : Measurable GA) (_hGB : Measurable GB) (hind : IndepFun GA GB μ)
    (hintA : ∀ i j, Integrable (fun ω => GA ω i j) μ)
    (hintB : ∀ i j, Integrable (fun ω => GB ω i j) μ)
    (hintMA : ∀ i j, Integrable (fun ω => mOdd (GA ω) i j) μ)
    (hintMB : ∀ i j, Integrable (fun ω => mOdd (GB ω) i j) μ)
    (hswapA : gammaB (Matrix.of fun i j => ∫ ω, GA ω i j ∂μ) =
      Matrix.of fun i j => ∫ ω, GA ω i j ∂μ)
    (hswapB : gammaB (Matrix.of fun i j => ∫ ω, GB ω i j ∂μ) =
      Matrix.of fun i j => ∫ ω, GB ω i j ∂μ) :
    ∫ ω, cvLLR (GA ω) (GB ω) ∂μ = 0 := by
  obtain ⟨hiAB, hAB⟩ := probability_integral_half GA GB hind hintB hintMA hswapB
  obtain ⟨hiBA, hBA⟩ := probability_integral_half GB GA hind.symm hintA hintMB hswapA
  simp only [cvLLR]
  rw [integral_const_mul, integral_add hiAB hiBA, hAB, hBA]
  norm_num

end Expectation

/-! ### Proposition 1(d) -/

/-- Jointly independent arrays, each invariant in law under its own map `σ i`, have a joint law
invariant under applying all the maps at once. -/
theorem prop_1d_sufficient_proof {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (R : ι → Ω → β) (hR : ∀ i, Measurable (R i))
    (hind : iIndepFun R μ) (σ : ι → β → β) (hσ : ∀ i, Measurable (σ i))
    (hexch : ∀ i, μ.map (fun ω => σ i (R i ω)) = μ.map (R i)) :
    μ.map (fun ω i => σ i (R i ω)) = μ.map (fun ω i => R i ω) := by
  have hind' : iIndepFun (fun i => σ i ∘ R i) μ := hind.comp σ hσ
  have h1 : μ.map (fun ω i => σ i (R i ω)) =
      Measure.pi (fun i => μ.map (fun ω => σ i (R i ω))) :=
    (iIndepFun_iff_map_fun_eq_pi_map (f := fun i => σ i ∘ R i)
      (fun i => ((hσ i).comp (hR i)).aemeasurable)).1 hind'
  have h2 : μ.map (fun ω i => R i ω) = Measure.pi (fun i => μ.map (R i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hR i).aemeasurable)).1 hind
  rw [h1, h2]
  simp only [hexch]

/-- The two-fair-bit example: entrywise independence and exchangeability hold, yet the event that
a fixed trial slot of `Y` equals `X₂` has probability `1` in one trial order of `Y` and `1/2` in
the other (average `3/4` under a uniformly random order). -/
theorem prop_1d_bits_proof :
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
  intro X Y
  have hc1 : (Finset.univ.filter fun ω => Y ω 1 = X ω 1).card = 2 := by decide
  have hc0 : (Finset.univ.filter fun ω => Y ω 0 = X ω 1).card = 4 := by decide
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [hc1]; norm_num
  · rw [hc0, hc1]; norm_num

/-- Independent trajectories have zero covariance between any two of their coordinates. -/
theorem prop_1d_product_cov_proof {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : Ω → T → ℝ) (_hX : Measurable X) (_hY : Measurable Y)
    (hind : IndepFun X Y μ) (s t : T) (hXs : Integrable (fun ω => X ω s) μ)
    (hYt : Integrable (fun ω => Y ω t) μ) :
    ∫ ω, (X ω s - ∫ ω', X ω' s ∂μ) * (Y ω t - ∫ ω', Y ω' t ∂μ) ∂μ = 0 := by
  have hind' : IndepFun (fun ω => X ω s - ∫ ω', X ω' s ∂μ)
      (fun ω => Y ω t - ∫ ω', Y ω' t ∂μ) μ :=
    hind.comp ((measurable_pi_apply s).sub_const _) ((measurable_pi_apply t).sub_const _)
  rw [hind'.integral_fun_mul_eq_mul_integral
    (hXs.sub (integrable_const _)).aestronglyMeasurable
    (hYt.sub (integrable_const _)).aestronglyMeasurable]
  simp [integral_sub hXs (integrable_const _)]

/-- Permuting whole trials preserves the trial multiset, trial sums and trial-summed products. -/
theorem prop_1d_pointwise_preserved_proof {N T : Type*} [Fintype N] (r : N → T → ℝ)
    (π : Equiv.Perm N) (s t : T) :
    Multiset.map (fun i => r (π i)) Finset.univ.val = Multiset.map r Finset.univ.val ∧
    ∑ i, r (π i) t = ∑ i, r i t ∧ ∑ i, r (π i) s * r (π i) t = ∑ i, r i s * r i t := by
  refine ⟨?_, Equiv.sum_comp π (fun i => r i t), Equiv.sum_comp π (fun i => r i s * r i t)⟩
  rw [show (fun i => r (π i)) = r ∘ π from rfl, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-! ### Proposition 2(a) -/

/-- If `X` and `Y` are independent and `σ ∘ Y` has the law of `Y`, then `(X, σ ∘ Y)` has the law
of `(X, Y)`. -/
theorem prop_2a_sufficient_proof {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → α) (Y : Ω → β)
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ) (σ : β → β)
    (hσ : Measurable σ) (hexch : μ.map (fun ω => σ (Y ω)) = μ.map Y) :
    μ.map (fun ω => (X ω, σ (Y ω))) = μ.map (fun ω => (X ω, Y ω)) := by
  have hind' : IndepFun X (fun ω => σ (Y ω)) μ := hind.comp measurable_id hσ
  have h1 : μ.map (fun ω => (X ω, σ (Y ω))) = (μ.map X).prod (μ.map fun ω => σ (Y ω)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (hσ.comp hY).aemeasurable).1 hind'
  have h2 : μ.map (fun ω => (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hind
  rw [h1, h2, hexch]

end SpikingTimeAsymmetry

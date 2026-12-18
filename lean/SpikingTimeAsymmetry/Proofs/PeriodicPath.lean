-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Defs.Basic
public import SpikingTimeAsymmetry.Defs.Examples
public import Mathlib.Algebra.Order.Star.Real

/-!
# The periodic-path counterexample

On the 8-state periodic path `(e₁, 0, e₂, 0, −e₁, 0, −e₂, 0)` in `ℝ²` the lag-one pair law is
exactly reversible, yet the split-half log-likelihood ratio of the per-trial fitted pair
covariances has exact expectation `1/5` over two independent uniform phases.

The fitted pair covariance of a 3-bin trial depends only on the phase modulo 4, and is an
explicit rational block matrix `gammaF S₀ S₁`. For odd phases the lag block `S₁` is symmetric,
so the reversal leaves the fit unchanged and the `P`-odd matrix vanishes; for even phases the
two relevant inverses are explicit rational matrices. The double sum collapses to
`½ Tr((Σ_a M_a)(Σ_b Γ_b)) / 64`, a finite rational computation.
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix

/-! ### Small matrix facts -/

theorem periodicPath_transpose_fin_two (a b c d : ℝ) : (!![a, b; c, d])ᵀ = !![a, c; b, d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem periodicPath_zero_fin_two : (0 : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 0; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem periodicPath_trace_fromBlocks (A B C D : Matrix (Fin 2) (Fin 2) ℝ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [trace, Fintype.sum_sum_type]

theorem periodicPath_gammaF_isHermitian {n : Type*} [Fintype n] (S0 St : Matrix n n ℝ) (h : S0ᵀ = S0) :
    (gammaF S0 St).IsHermitian := by
  unfold IsHermitian gammaF
  rw [fromBlocks_conjTranspose]
  simp [conjTranspose_eq_transpose_of_trivial, h]

theorem periodicPath_gammaB_gammaF {n : Type*} [Fintype n] [DecidableEq n] (S0 St : Matrix n n ℝ) :
    gammaB (gammaF S0 St) = gammaF S0 Stᵀ := by
  unfold gammaB swapP gammaF
  simp [fromBlocks_multiply]

theorem periodicPath_posDef_of_lower_bound {n : Type*} [Fintype n] {G : Matrix n n ℝ}
    (hG : G.IsHermitian) {c : ℝ} (hc : 0 < c)
    (h : ∀ x : n → ℝ, c * (star x ⬝ᵥ x) ≤ star x ⬝ᵥ (G *ᵥ x)) : G.PosDef :=
  PosDef.of_dotProduct_mulVec_pos hG fun x hx =>
    lt_of_lt_of_le (mul_pos hc (dotProduct_star_self_pos_iff.mpr hx)) (h x)

/-! ### The path -/

theorem periodicPath_cycleState_val (k : Fin 8) : cycleState k.val = cyclePath k := by
  unfold cycleState
  congr 1
  ext
  simp [Nat.mod_eq_of_lt k.isLt]

theorem periodicPath_cycleState_succ (k : Fin 8) : cycleState (k.val + 1) = cyclePath (k + 1) := by
  unfold cycleState
  congr 1

/-- The lag-one pair law of the periodic path is reversible. -/
theorem periodicPath_pairLaw_reversible (g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) :
    ∑ k : Fin 8, g (cycleState k.val) (cycleState (k.val + 1)) =
      ∑ k : Fin 8, g (cycleState (k.val + 1)) (cycleState k.val) := by
  simp only [periodicPath_cycleState_val, periodicPath_cycleState_succ, Fin.sum_univ_eight]
  simp [cyclePath]
  ring

/-! ### The fitted pair covariances

Phases `ph` and `ph + 4` give the same fit (the trial is negated). -/

theorem periodicPath_fit0 : trialFit (periodicTrial 0) = gammaF !![3/8, 0; 0, 3/8] !![0, -1/4; 0, 0] := by
  refine congrArg₂ gammaF ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [periodicTrial, cycleState, cyclePath, vecMulVec] <;> norm_num

theorem periodicPath_fit1 : trialFit (periodicTrial 1) = gammaF !![1/4, 0; 0, 1/2] !![0, 0; 0, -1/4] := by
  refine congrArg₂ gammaF ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [periodicTrial, cycleState, cyclePath, vecMulVec] <;> norm_num

theorem periodicPath_fit2 : trialFit (periodicTrial 2) = gammaF !![3/8, 0; 0, 3/8] !![0, 0; 1/4, 0] := by
  refine congrArg₂ gammaF ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [periodicTrial, cycleState, cyclePath, vecMulVec] <;> norm_num

theorem periodicPath_fit3 : trialFit (periodicTrial 3) = gammaF !![1/2, 0; 0, 1/4] !![-1/4, 0; 0, 0] := by
  refine congrArg₂ gammaF ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [periodicTrial, cycleState, cyclePath, vecMulVec] <;> norm_num

theorem periodicPath_fit4 : trialFit (periodicTrial 4) = gammaF !![3/8, 0; 0, 3/8] !![0, -1/4; 0, 0] := by
  refine congrArg₂ gammaF ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [periodicTrial, cycleState, cyclePath, vecMulVec] <;> norm_num

theorem periodicPath_fit5 : trialFit (periodicTrial 5) = gammaF !![1/4, 0; 0, 1/2] !![0, 0; 0, -1/4] := by
  refine congrArg₂ gammaF ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [periodicTrial, cycleState, cyclePath, vecMulVec] <;> norm_num

theorem periodicPath_fit6 : trialFit (periodicTrial 6) = gammaF !![3/8, 0; 0, 3/8] !![0, 0; 1/4, 0] := by
  refine congrArg₂ gammaF ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [periodicTrial, cycleState, cyclePath, vecMulVec] <;> norm_num

theorem periodicPath_fit7 : trialFit (periodicTrial 7) = gammaF !![1/2, 0; 0, 1/4] !![-1/4, 0; 0, 0] := by
  refine congrArg₂ gammaF ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [periodicTrial, cycleState, cyclePath, vecMulVec] <;> norm_num

/-! ### Positive definiteness -/

theorem periodicPath_posDefA : (gammaF !![3/8, 0; 0, 3/8] !![0, -1/4; 0, 0] :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).PosDef := by
  refine periodicPath_posDef_of_lower_bound (periodicPath_gammaF_isHermitian _ _ (by rw [periodicPath_transpose_fin_two]))
    (c := 1/8) (by norm_num) fun x => ?_
  simp [dotProduct, mulVec, gammaF, Fintype.sum_sum_type, Fin.sum_univ_two, periodicPath_transpose_fin_two]
  nlinarith [sq_nonneg (x (Sum.inl 0) - x (Sum.inr 1)), sq_nonneg (x (Sum.inl 1) + x (Sum.inr 0)),
    sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inl 1)), sq_nonneg (x (Sum.inr 0)),
    sq_nonneg (x (Sum.inr 1))]

theorem periodicPath_posDefB : (gammaF !![1/4, 0; 0, 1/2] !![0, 0; 0, -1/4] :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).PosDef := by
  refine periodicPath_posDef_of_lower_bound (periodicPath_gammaF_isHermitian _ _ (by rw [periodicPath_transpose_fin_two]))
    (c := 1/8) (by norm_num) fun x => ?_
  simp [dotProduct, mulVec, gammaF, Fintype.sum_sum_type, Fin.sum_univ_two, periodicPath_transpose_fin_two]
  nlinarith [sq_nonneg (x (Sum.inl 1) - x (Sum.inr 1)),
    sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inl 1)), sq_nonneg (x (Sum.inr 0)),
    sq_nonneg (x (Sum.inr 1))]

theorem periodicPath_posDefC : (gammaF !![3/8, 0; 0, 3/8] !![0, 0; 1/4, 0] :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).PosDef := by
  refine periodicPath_posDef_of_lower_bound (periodicPath_gammaF_isHermitian _ _ (by rw [periodicPath_transpose_fin_two]))
    (c := 1/8) (by norm_num) fun x => ?_
  simp [dotProduct, mulVec, gammaF, Fintype.sum_sum_type, Fin.sum_univ_two, periodicPath_transpose_fin_two]
  nlinarith [sq_nonneg (x (Sum.inl 1) + x (Sum.inr 0)), sq_nonneg (x (Sum.inl 1) - x (Sum.inr 0)),
    sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inl 1)), sq_nonneg (x (Sum.inr 0)),
    sq_nonneg (x (Sum.inr 1))]

theorem periodicPath_posDefD : (gammaF !![1/2, 0; 0, 1/4] !![-1/4, 0; 0, 0] :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).PosDef := by
  refine periodicPath_posDef_of_lower_bound (periodicPath_gammaF_isHermitian _ _ (by rw [periodicPath_transpose_fin_two]))
    (c := 1/8) (by norm_num) fun x => ?_
  simp [dotProduct, mulVec, gammaF, Fintype.sum_sum_type, Fin.sum_univ_two, periodicPath_transpose_fin_two]
  nlinarith [sq_nonneg (x (Sum.inl 0) - x (Sum.inr 0)),
    sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inl 1)), sq_nonneg (x (Sum.inr 0)),
    sq_nonneg (x (Sum.inr 1))]

/-- Every fitted pair covariance of a 3-bin trial of the periodic path is positive definite. -/
theorem periodicPath_fit_posDef (ph : Fin 8) : (trialFit (periodicTrial ph)).PosDef := by
  have h0 : (trialFit (periodicTrial 0)).PosDef := by rw [periodicPath_fit0]; exact periodicPath_posDefA
  have h1 : (trialFit (periodicTrial 1)).PosDef := by rw [periodicPath_fit1]; exact periodicPath_posDefB
  have h2 : (trialFit (periodicTrial 2)).PosDef := by rw [periodicPath_fit2]; exact periodicPath_posDefC
  have h3 : (trialFit (periodicTrial 3)).PosDef := by rw [periodicPath_fit3]; exact periodicPath_posDefD
  have h4 : (trialFit (periodicTrial 4)).PosDef := by rw [periodicPath_fit4]; exact periodicPath_posDefA
  have h5 : (trialFit (periodicTrial 5)).PosDef := by rw [periodicPath_fit5]; exact periodicPath_posDefB
  have h6 : (trialFit (periodicTrial 6)).PosDef := by rw [periodicPath_fit6]; exact periodicPath_posDefC
  have h7 : (trialFit (periodicTrial 7)).PosDef := by rw [periodicPath_fit7]; exact periodicPath_posDefD
  fin_cases ph
  exacts [h0, h1, h2, h3, h4, h5, h6, h7]

/-! ### Explicit inverses and the `P`-odd matrices -/

theorem periodicPath_invA : (gammaF !![3/8, 0; 0, 3/8] !![0, -1/4; 0, 0] :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)⁻¹ =
      fromBlocks !![24/5, 0; 0, 8/3] !![0, 16/5; 0, 0] !![0, 0; 16/5, 0] !![8/3, 0; 0, 24/5] := by
  apply inv_eq_right_inv
  rw [gammaF, fromBlocks_multiply, ← fromBlocks_one, periodicPath_transpose_fin_two, one_fin_two,
    periodicPath_zero_fin_two]
  simp
  norm_num

theorem periodicPath_invAb : (gammaF !![3/8, 0; 0, 3/8] !![0, 0; -1/4, 0] :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)⁻¹ =
      fromBlocks !![8/3, 0; 0, 24/5] !![0, 0; 16/5, 0] !![0, 16/5; 0, 0] !![24/5, 0; 0, 8/3] := by
  apply inv_eq_right_inv
  rw [gammaF, fromBlocks_multiply, ← fromBlocks_one, periodicPath_transpose_fin_two, one_fin_two,
    periodicPath_zero_fin_two]
  simp
  norm_num

theorem periodicPath_invC : (gammaF !![3/8, 0; 0, 3/8] !![0, 0; 1/4, 0] :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)⁻¹ =
      fromBlocks !![8/3, 0; 0, 24/5] !![0, 0; -16/5, 0] !![0, -16/5; 0, 0] !![24/5, 0; 0, 8/3] := by
  apply inv_eq_right_inv
  rw [gammaF, fromBlocks_multiply, ← fromBlocks_one, periodicPath_transpose_fin_two, one_fin_two,
    periodicPath_zero_fin_two]
  simp
  norm_num

theorem periodicPath_invCb : (gammaF !![3/8, 0; 0, 3/8] !![0, 1/4; 0, 0] :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)⁻¹ =
      fromBlocks !![24/5, 0; 0, 8/3] !![0, -16/5; 0, 0] !![0, 0; -16/5, 0] !![8/3, 0; 0, 24/5] := by
  apply inv_eq_right_inv
  rw [gammaF, fromBlocks_multiply, ← fromBlocks_one, periodicPath_transpose_fin_two, one_fin_two,
    periodicPath_zero_fin_two]
  simp
  norm_num

theorem periodicPath_mOddA : mOdd (gammaF !![3/8, 0; 0, 3/8] !![0, -1/4; 0, 0] :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      fromBlocks !![-32/15, 0; 0, 32/15] !![0, -16/5; 16/5, 0] !![0, 16/5; -16/5, 0]
        !![32/15, 0; 0, -32/15] := by
  rw [mOdd, periodicPath_gammaB_gammaF, periodicPath_transpose_fin_two, periodicPath_invAb, periodicPath_invA]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem periodicPath_mOddC : mOdd (gammaF !![3/8, 0; 0, 3/8] !![0, 0; 1/4, 0] :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      fromBlocks !![32/15, 0; 0, -32/15] !![0, -16/5; 16/5, 0] !![0, 16/5; -16/5, 0]
        !![-32/15, 0; 0, 32/15] := by
  rw [mOdd, periodicPath_gammaB_gammaF, periodicPath_transpose_fin_two, periodicPath_invCb, periodicPath_invC]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- A pair covariance with symmetric lag block is fixed by the reversal, so its `P`-odd matrix
vanishes. -/
theorem periodicPath_mOdd_of_symm {n : Type*} [Fintype n] [DecidableEq n] (S0 St : Matrix n n ℝ)
    (h : Stᵀ = St) : mOdd (gammaF S0 St) = 0 := by
  rw [mOdd, periodicPath_gammaB_gammaF, h, sub_self]

theorem periodicPath_mOddB : mOdd (gammaF !![1/4, 0; 0, 1/2] !![0, 0; 0, -1/4] :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = 0 :=
  periodicPath_mOdd_of_symm _ _ (by rw [periodicPath_transpose_fin_two])

theorem periodicPath_mOddD : mOdd (gammaF !![1/2, 0; 0, 1/4] !![-1/4, 0; 0, 0] :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = 0 :=
  periodicPath_mOdd_of_symm _ _ (by rw [periodicPath_transpose_fin_two])

/-! ### The expected split-half log-likelihood ratio -/

/-- The double sum of split-half log-likelihood ratios is half the trace of the product of the
summed `P`-odd matrices and the summed fits. -/
theorem periodicPath_double_sum {n : Type*} [Fintype n] [DecidableEq n]
    (F : Fin 8 → Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    ∑ a : Fin 8, ∑ b : Fin 8, cvLLR (F a) (F b) =
      (1 / 2 : ℝ) * ((∑ a, mOdd (F a)) * ∑ b, F b).trace := by
  have key : ((∑ a, mOdd (F a)) * ∑ b, F b).trace =
      ∑ a : Fin 8, ∑ b : Fin 8, (mOdd (F a) * F b).trace := by
    simp only [Finset.sum_mul, Finset.mul_sum, trace_sum]
    exact Finset.sum_comm
  have swap : ∑ a : Fin 8, ∑ b : Fin 8, (mOdd (F b) * F a).trace =
      ∑ a : Fin 8, ∑ b : Fin 8, (mOdd (F a) * F b).trace := Finset.sum_comm
  rw [key]
  simp only [cvLLR, ← Finset.mul_sum, Finset.sum_add_distrib, swap]
  ring

theorem periodicPath_expected_cvLLR :
    (1 / 64 : ℝ) * ∑ a : Fin 8, ∑ b : Fin 8,
      cvLLR (trialFit (periodicTrial a)) (trialFit (periodicTrial b)) = 1 / 5 := by
  rw [periodicPath_double_sum]
  simp only [Fin.sum_univ_eight, periodicPath_fit0, periodicPath_fit1, periodicPath_fit2, periodicPath_fit3, periodicPath_fit4, periodicPath_fit5, periodicPath_fit6,
    periodicPath_fit7, periodicPath_mOddA, periodicPath_mOddB, periodicPath_mOddC, periodicPath_mOddD, add_zero]
  simp only [gammaF, periodicPath_transpose_fin_two, fromBlocks_add, fromBlocks_multiply,
    periodicPath_trace_fromBlocks]
  simp [trace_fin_two_of]
  norm_num

/-- Proposition 1(c), Counterexample (i): on the stationary 8-state periodic path
`(e₁, 0, e₂, 0, −e₁, 0, −e₂, 0)` with uniform random phase, the lag-one pair law is exactly
reversible, every fitted pair covariance of a 3-bin trial (separate endpoint centering,
endpoint-symmetrized marginal, ridge `I/4`) is strictly positive definite, and yet the exact
expected split-half log-likelihood ratio over two independent uniform phases is `1/5 ≠ 0`. -/
theorem prop_1c_counterexample_i_proof :
    (∀ g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ,
      ∑ k : Fin 8, g (cycleState k.val) (cycleState (k.val + 1)) =
        ∑ k : Fin 8, g (cycleState (k.val + 1)) (cycleState k.val)) ∧
    (∀ ph : Fin 8, (trialFit (periodicTrial ph)).PosDef) ∧
    (1 / 64 : ℝ) * ∑ a : Fin 8, ∑ b : Fin 8,
      cvLLR (trialFit (periodicTrial a)) (trialFit (periodicTrial b)) = 1 / 5 :=
  ⟨periodicPath_pairLaw_reversible, periodicPath_fit_posDef, periodicPath_expected_cvLLR⟩

end SpikingTimeAsymmetry

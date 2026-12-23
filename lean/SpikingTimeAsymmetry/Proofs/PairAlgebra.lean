-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import SpikingTimeAsymmetry.Proofs.GaussianKL
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix MeasureTheory ProbabilityTheory InformationTheory
open scoped Kronecker

variable {n : Type*} [Fintype n] [DecidableEq n]

/- Each Schur complement is positive semidefinite and has nonzero determinant. -/
theorem setup_lambdaP_posDef_proof (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    (lambdaP S0 St).PosDef := by
  have h₀ : S0.PosDef := h.submatrix (e := Sum.inl) Sum.inl_injective
  let _ : Invertible S0 := h₀.isUnit.invertible
  have hf : (fromBlocks S0 St Stᴴ S0).PosSemidef := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact h.posSemidef
  have h₁ := (h₀.fromBlocks₁₁ St S0).mp hf
  have h₂ := (h₀.fromBlocks₂₂ S0 St).mp hf
  rw [conjTranspose_eq_transpose_of_trivial] at h₁ h₂
  have hd := h.det_pos.ne'
  unfold gammaF at hd
  refine PosDef.smul (PosDef.add (h₁.posDef_iff_det_ne_zero.mpr ?_)
    (h₂.posDef_iff_det_ne_zero.mpr ?_)) (by norm_num)
  · rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv] at hd
    exact right_ne_zero_of_mul hd
  · rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv] at hd
    exact right_ne_zero_of_mul hd

private lemma pair_swap_sq :
    (swapP : Matrix (n ⊕ n) (n ⊕ n) ℝ) * swapP = 1 := by
  simp [swapP, fromBlocks_multiply, fromBlocks_one]

theorem prop_1a_det_proof (G : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (swapP : Matrix (n ⊕ n) (n ⊕ n) ℝ) * swapP = 1 ∧ (gammaB G).det = G.det := by
  refine ⟨pair_swap_sq, ?_⟩
  unfold gammaB
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, pair_swap_sq, det_one, one_mul]

private lemma pair_swap (S0 St : Matrix n n ℝ) :
    gammaB (gammaF S0 St) = fromBlocks S0 Stᵀ St S0 := by
  simp [gammaB, swapP, gammaF, fromBlocks_multiply]

private lemma pair_posB {S0 St : Matrix n n ℝ} (h : (gammaF S0 St).PosDef) :
    (gammaB (gammaF S0 St)).PosDef := by
  rw [pair_swap]
  have hs := h.submatrix (Equiv.sumComm n n).injective
  simpa only [gammaF, Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap] using hs

theorem prop_1a_trace_form_proof (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    pairAsym S0 St =
      (1 / 2 : ℝ) * ((gammaB (gammaF S0 St))⁻¹ * (gammaF S0 St - gammaB (gammaF S0 St))).trace := by
  rw [pairAsym, Matrix.mul_sub, nonsing_inv_mul _
    (isUnit_iff_isUnit_det _ |>.mp (pair_posB h).isUnit)]

theorem prop_1a_gaussKL_proof (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    gaussKL (gammaF S0 St) (gammaB (gammaF S0 St)) = pairAsym S0 St := by
  rw [gaussKL, (prop_1a_det_proof _).2, div_self h.det_pos.ne', Real.log_one, add_zero,
    pairAsym, trace_sub, trace_one]

/- Swap conjugation makes the two directions of this trace equal. -/
private lemma pair_trace_reverse (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (A⁻¹ * gammaB A).trace = ((gammaB A)⁻¹ * A).trace := by
  have hp : (swapP : Matrix (n ⊕ n) (n ⊕ n) ℝ)⁻¹ = swapP :=
    Matrix.inv_eq_left_inv pair_swap_sq
  unfold gammaB
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hp, ← Matrix.mul_assoc,
    trace_mul_cycle, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/- Vectorization turns the trace into the positive definite quadratic form with
Kronecker product of the two precision matrices. -/
private lemma pair_trace_pos {A B : Matrix n n ℝ} (ha : A.PosDef) (hb : B.PosDef)
    (hne : A ≠ B) :
    0 < (B⁻¹ * A - 1).trace + (A⁻¹ * B - 1).trace := by
  have hu := (isUnit_iff_isUnit_det _).mp ha.isUnit
  have hv := (isUnit_iff_isUnit_det _).mp hb.isUnit
  have hd : (A - B)ᴴ = A - B := by
    rw [conjTranspose_sub, ha.isHermitian.eq, hb.isHermitian.eq]
  have hp := (ha.inv.transpose.kronecker hb.inv).dotProduct_mulVec_pos
    (vec_eq_zero_iff.not.mpr (sub_ne_zero.mpr hne))
  rw [kronecker_mulVec_vec, transpose_transpose, star_vec_dotProduct_vec, hd, trace_mul_comm] at hp
  have hid : B⁻¹ * (A - B) * A⁻¹ = B⁻¹ - A⁻¹ := by
    rw [Matrix.mul_sub, nonsing_inv_mul _ hv, Matrix.sub_mul,
      mul_nonsing_inv_cancel_right _ _ hu, Matrix.one_mul]
  rw [hid, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, nonsing_inv_mul _ hu,
    nonsing_inv_mul _ hv, trace_sub, trace_sub, trace_sub] at hp
  rw [trace_sub, trace_sub]
  linarith only [hp]

private lemma pair_zero {S0 St : Matrix n n ℝ} (h : (gammaF S0 St).PosDef)
    (heq : gammaF S0 St = gammaB (gammaF S0 St)) : pairAsym S0 St = 0 := by
  rw [prop_1a_trace_form_proof _ _ h, sub_eq_zero.mpr heq, Matrix.mul_zero, trace_zero, mul_zero]

private lemma pair_pos {S0 St : Matrix n n ℝ} (h : (gammaF S0 St).PosDef)
    (hne : gammaF S0 St ≠ gammaB (gammaF S0 St)) : 0 < pairAsym S0 St := by
  have hp := pair_trace_pos h (pair_posB h) hne
  rw [trace_sub, trace_sub, pair_trace_reverse] at hp
  rw [pairAsym, trace_sub]
  linarith only [hp]

theorem prop_1a_nonneg_proof (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    0 ≤ pairAsym S0 St := by
  by_cases heq : gammaF S0 St = gammaB (gammaF S0 St)
  · exact (pair_zero h heq).ge
  · exact (pair_pos h heq).le

theorem prop_1a_eq_zero_iff_proof (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    pairAsym S0 St = 0 ↔ antiPart St = 0 := by
  have heq : gammaF S0 St = gammaB (gammaF S0 St) ↔ antiPart St = 0 := by
    rw [pair_swap, gammaF, fromBlocks_inj, antiPart, smul_eq_zero, sub_eq_zero]
    simp [eq_comm]
  exact ⟨fun hz => heq.mp (by_contra fun hn => (pair_pos h hn).ne' hz),
    fun hq => pair_zero h (heq.mpr hq)⟩

theorem prop_1a_klDiv_proof
    (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    klDiv (multivariateGaussian 0 (gammaF S0 St)) (multivariateGaussian 0 (gammaB (gammaF S0 St))) =
      ENNReal.ofReal (pairAsym S0 St) := by
  rw [gaussianKL_closedForm _ _ h (pair_posB h), prop_1a_gaussKL_proof _ _ h]

theorem prop_1c_counterexample_ii_proof {V : Type*} [AddCommGroup V] [Module ℝ V] (r1 r2 : V)
    (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef) :
    r1 - (1 / 2 : ℝ) • (r1 + r2) = -(r2 - (1 / 2 : ℝ) • (r1 + r2)) ∧
    cvLLR (gammaF S0 St) (gammaF S0 St) = pairAsym S0 St ∧ 0 ≤ pairAsym S0 St := by
  refine ⟨?_, ?_, prop_1a_nonneg_proof _ _ h⟩
  · module
  · rw [cvLLR, mOdd, Matrix.sub_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h.isUnit),
      pairAsym]
    ring

/-- Counterexample (ii) for fits that do not change when all residuals change sign. -/
theorem prop_1c_counterexample_ii_fit_proof {V : Type*} [AddCommGroup V] [Module ℝ V]
    (fit : V → Matrix (n ⊕ n) (n ⊕ n) ℝ) (heven : ∀ r, fit (-r) = fit r) (x1 x2 : V)
    (S0 St : Matrix n n ℝ) (hfit : fit (x1 - (1 / 2 : ℝ) • (x1 + x2)) = gammaF S0 St)
    (h : (gammaF S0 St).PosDef) :
    cvLLR (fit (x1 - (1 / 2 : ℝ) • (x1 + x2))) (fit (x2 - (1 / 2 : ℝ) • (x1 + x2))) =
      pairAsym S0 St ∧ (0 < pairAsym S0 St ↔ antiPart St ≠ 0) := by
  obtain ⟨hneg, hcollapse, hnonneg⟩ := prop_1c_counterexample_ii_proof x1 x2 S0 St h
  have hfit2 : fit (x2 - (1 / 2 : ℝ) • (x1 + x2)) = gammaF S0 St := by
    rw [← heven, ← hneg, hfit]
  rw [hfit, hfit2]
  refine ⟨hcollapse, fun hpos hzero => ?_, fun hne => lt_of_le_of_ne hnonneg fun hzero => hne ?_⟩
  · exact hpos.ne' ((prop_1a_eq_zero_iff_proof S0 St h).mpr hzero)
  · exact (prop_1a_eq_zero_iff_proof S0 St h).mp hzero.symm

end SpikingTimeAsymmetry

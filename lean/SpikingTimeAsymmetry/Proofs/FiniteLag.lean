-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Defs.Basic
import SpikingTimeAsymmetry.Proofs.OrnsteinUhlenbeck
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace SpikingTimeAsymmetry
open Matrix

noncomputable section

private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ
private def marginal : Mat₂ := !![4, 0; 0, 1]
private def lag (x y z : ℝ) : Mat₂ := !![4*x, 0; -z, y]
private def schurDet (x y z : ℝ) := 4 * (1 - x^2) * (1 - y^2) - z^2
private def pooledDet (x y z : ℝ) := schurDet x y z + 13 / 64 * z^4

private lemma marginal_inv : marginal⁻¹ = !![1/4, 0; 0, 1] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [marginal, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private lemma marginal_pos : marginal.PosDef := by
  have he : marginal = diagonal ![4, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [marginal]
  rw [he, posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/- The two decay factors are related by the fourth power. -/
private lemma lag_exp_bounds :
    0.778800783 ≤ Real.exp (-1/4) ∧ Real.exp (-1/4) ≤ 0.778800784 ∧
    0.367879441 ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ 0.367879442 := by
  have h : Real.exp (-1/4) ^ 4 = Real.exp (-1) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hl := Real.exp_neg_one_gt_d9
  have hu := Real.exp_neg_one_lt_d9
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · by_contra! hn
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le hn.le 4
    rw [h] at hp
    linarith only [hp, hl]
  · by_contra! hn
    have hp := pow_le_pow_left₀ (by norm_num) hn.le 4
    rw [h] at hp
    linarith only [hp, hu]

private lemma lag_cov :
    ouLagCov (!![-1/2, -2; 0, -2] : Mat₂) marginal (1/2) =
      lag (Real.exp (-1/4)) (Real.exp (-1))
        (4/3 * (Real.exp (-1/4) - Real.exp (-1))) := by
  let U : Mat₂ := !![1, 0; -4/3, 1]
  let v : Fin 2 → ℝ := ![-1/4, -1]
  have hu : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
    norm_num [U]
  have hui : U⁻¹ = !![1, 0; 4/3, 1] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have he : (1/2 : ℝ) • (!![-1/2, -2; 0, -2] : Mat₂)ᵀ = U * diagonal v * U⁻¹ := by
    rw [hui]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num [U, v]
  rw [ouLagCov, he, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, hui]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [lag, marginal, U, v, ← Real.exp_eq_exp_ℝ]
  ring

private lemma schur_det (x y z : ℝ) :
    (marginal - lag x y z * marginal⁻¹ * (lag x y z)ᵀ).det = schurDet x y z := by
  rw [det_fin_two, marginal_inv]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.transpose_apply]
  simp [marginal, lag, schurDet]
  ring

private lemma pooled_det (x y z : ℝ) (hz : z = 4/3 * (x - y)) :
    (lambdaP marginal (lag x y z)).det = pooledDet x y z := by
  rw [det_fin_two, lambdaP, marginal_inv, hz]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.smul_apply]
  simp [marginal, lag, pooledDet, schurDet]
  ring

private lemma lag_pair_formula (x y z : ℝ) (hd : 0 < schurDet x y z) :
    pairAsym marginal (lag x y z) = z^2 * (1 - x*y) / schurDet x y z := by
  have hu : IsUnit (marginal - lag x y z * marginal⁻¹ * (lag x y z)ᵀ).det := by
    rw [schur_det, isUnit_iff_ne_zero]
    exact hd.ne'
  rw [ou_pairAsym_schur _ _ (isUnit_iff_ne_zero.mpr marginal_pos.det_pos.ne') hu,
    Matrix.inv_def, Ring.inverse_eq_inv, schur_det, adjugate_fin_two, marginal_inv]
  simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    smul_eq_mul, Matrix.sub_apply, Matrix.transpose_apply]
  simp [marginal, lag, div_eq_mul_inv]
  ring

private lemma lag_rot_formula (x y z : ℝ) (hz : z = 4/3 * (x-y)) :
    rotScore marginal (lag x y z) =
      (z^2 / 2 * (2 - x^2 - y^2 - z^2/4)) / pooledDet x y z := by
  rw [rotScore, Matrix.inv_def, Ring.inverse_eq_inv, pooled_det _ _ _ hz, adjugate_fin_two,
    lambdaP, antiPart, marginal_inv]
  simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    smul_eq_mul, Matrix.sub_apply, Matrix.transpose_apply, Matrix.add_apply]
  simp [marginal, lag, div_eq_mul_inv]
  ring

/- In dimension two the leading diagonal entry and determinant suffice. -/
private lemma lag_pos_two (M : Mat₂) (hs : Mᵀ = M) (ha : 0 < M 0 0)
    (hd : 0 < M.det) : M.PosDef := by
  have h10 : M 1 0 = M 0 1 := congrArg (fun A : Mat₂ => A 0 1) hs
  rw [det_fin_two, h10] at hd
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun u hu => ?_
  · rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial, h10]
  by_cases hy : u 1 = 0
  · have hx : u 0 ≠ 0 := by
      intro h
      apply hu
      funext i
      fin_cases i <;> simp [hy, h]
    rw [hy]
    linarith only [mul_pos ha (sq_pos_of_ne_zero hx)]
  · apply pos_of_mul_pos_right _ ha.le
    linarith only [mul_pos hd (sq_pos_of_ne_zero hy), sq_nonneg (M 0 0 * u 0 + M 0 1 * u 1)]

private lemma lag_pair_pos (x y z : ℝ) (hx : x^2 < 1) (hd : 0 < schurDet x y z) :
    (gammaF marginal (lag x y z)).PosDef := by
  have hS := marginal_pos
  let _ : Invertible marginal := hS.isUnit.invertible
  have hsym : marginalᵀ = marginal := ou_transpose_of_posDef hS
  have hC : (marginal - lag x y z * marginal⁻¹ * (lag x y z)ᵀ).PosDef := by
    apply lag_pos_two
    · simp only [transpose_sub, transpose_mul, transpose_transpose, transpose_nonsing_inv,
        hsym, Matrix.mul_assoc]
    · rw [marginal_inv]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
      simp [lag, marginal]
      linarith
    · rwa [schur_det]
  have hsemi : (gammaF marginal (lag x y z)).PosSemidef := by
    have hps := (hS.fromBlocks₂₂ marginal (lag x y z))
    rw [conjTranspose_eq_transpose_of_trivial] at hps
    exact hps.mpr hC.posSemidef
  rw [hsemi.posDef_iff_det_ne_zero, gammaF, det_fromBlocks₂₂, invOf_eq_nonsing_inv]
  exact mul_ne_zero hS.det_pos.ne' hC.det_pos.ne'

/- Rational enclosures for the scalar expressions. All endpoints are rounded outwards. -/
private lemma lag_score_bounds {x y z : ℝ}
    (hx : 0.778800783 ≤ x) (hX : x ≤ 0.778800784)
    (hy : 0.367879441 ≤ y) (hY : y ≤ 0.367879442) (hz : z = 4 / 3 * (x - y)) :
    (gammaF marginal (lag x y z)).PosDef ∧
      |pairAsym marginal (lag x y z) - 0.201929| < 5e-7 ∧
      |rotScore marginal (lag x y z) - 0.164575| < 5e-7 := by
  have hz₁ : 0.547895121 ≤ z := by linarith only [hx, hY, hz]
  have hz₂ : z ≤ 0.547895125 := by linarith only [hX, hy, hz]
  have hx₀ : 0 ≤ x := by linarith only [hx]
  have hy₀ : 0 ≤ y := by linarith only [hy]
  have hz₀ : 0 ≤ z := by linarith only [hz₁]
  have ha : 0.60653065 ≤ x^2 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 2)
  have hA : x^2 ≤ 0.60653067 :=
    le_trans (pow_le_pow_left₀ hx₀ hX 2) (by norm_num)
  have hb : 0.13533528 ≤ y^2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hy 2)
  have hB : y^2 ≤ 0.13533529 :=
    le_trans (pow_le_pow_left₀ hy₀ hY 2) (by norm_num)
  have hc : 0.30018906 ≤ z^2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hz₁ 2)
  have hC : z^2 ≤ 0.30018907 :=
    le_trans (pow_le_pow_left₀ hz₀ hz₂ 2) (by norm_num)
  have hp : 0.28650479 ≤ x*y :=
    le_trans (by norm_num) (mul_le_mul hx hy (by norm_num) hx₀)
  have hP : x*y ≤ 0.28650480 :=
    le_trans (mul_le_mul hX hY hy₀ (by norm_num)) (by norm_num)
  have hd : 1.0606870 ≤ schurDet x y z := by
    unfold schurDet
    linarith only [hC, mul_le_mul (sub_le_sub_left hA 1) (sub_le_sub_left hB 1)
      (by norm_num) (by linarith only [hA])]
  have hD : schurDet x y z ≤ 1.0606873 := by
    unfold schurDet
    linarith only [hc, mul_le_mul (sub_le_sub_left ha 1) (sub_le_sub_left hb 1)
      (by linarith only [hB]) (by norm_num)]
  have hl : 1.0789912 ≤ pooledDet x y z := by
    unfold pooledDet
    linarith only [hd, pow_le_pow_left₀ (by norm_num) hc 2]
  have hL : pooledDet x y z ≤ 1.0789917 := by
    unfold pooledDet
    linarith only [hD, pow_le_pow_left₀ (sq_nonneg z) hC 2]
  have hd₀ : 0 < schurDet x y z := by linarith only [hd]
  have hl₀ : 0 < pooledDet x y z := by linarith only [hl]
  refine ⟨lag_pair_pos x y z (by linarith only [hA]) hd₀, ?_, ?_⟩
  · rw [lag_pair_formula x y z hd₀, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
      lt_div_iff₀ hd₀, div_lt_iff₀ hd₀]
    constructor
    · linarith only [hD, mul_le_mul hc (sub_le_sub_left hP 1) (by norm_num) (sq_nonneg z)]
    · linarith only [hd, mul_le_mul hC (sub_le_sub_left hp 1)
        (by linarith only [hP]) (by norm_num)]
  · rw [lag_rot_formula x y z hz, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
      lt_div_iff₀ hl₀, div_lt_iff₀ hl₀]
    have hn : 1.1830867 ≤ 2 - x^2 - y^2 - z^2/4 := by linarith only [hA, hB, hC]
    have hN : 2 - x^2 - y^2 - z^2/4 ≤ 1.1830869 := by linarith only [ha, hb, hc]
    constructor
    · linarith only [hL, mul_le_mul hc hn (by norm_num) (sq_nonneg z)]
    · linarith only [hl, mul_le_mul hC hN (by linarith only [hn]) (by norm_num)]

theorem setup_finite_lag_example_proof :
    let S0 : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 1]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := (-D + J) * S0⁻¹
    A * S0 + S0 * Aᵀ = -(2 : ℝ) • D ∧ (gammaF S0 (ouLagCov A S0 (1 / 2))).PosDef ∧
      |pairAsym S0 (ouLagCov A S0 (1 / 2)) - 0.201929| < 5e-7 ∧
      |rotScore S0 (ouLagCov A S0 (1 / 2)) - 0.164575| < 5e-7 := by
  intro S0 D J A
  have hS : S0 = marginal := rfl
  have ha : A = !![-1/2, -2; 0, -2] := by
    unfold A
    rw [hS, marginal_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num [D, J]
  rw [ha, hS, lag_cov]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.transpose_apply] <;> norm_num [D, marginal]
  · obtain ⟨hx, hX, hy, hY⟩ := lag_exp_bounds
    exact lag_score_bounds hx hX hy hY rfl

end

end SpikingTimeAsymmetry

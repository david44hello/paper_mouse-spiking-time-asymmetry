-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Explicit finite examples

Closed-form verification of four explicit small-dimensional examples:

* a reversible two-dimensional Gaussian VAR(1) (`Σ₀ = I`, symmetric lag covariance) whose signed
  one-step predictive asymmetry is nonzero, `Δ𝒯 = ½ log(55/58)`;
* a non-reversible two-dimensional VAR(1) whose forward and time-reversed lag covariances give the
  same `Δ𝒯 = ½ log(55/58)` while the symmetrized lag covariance gives `Δ𝒯 = 0`;
* a four-dimensional example where symmetrizing an antisymmetric within-block lag covariance
  removes the lagged self-information `I_self = −log(21/25)`;
* a pair process that is independent at each fixed time yet has pair time asymmetry `4/3`.

All four are reduced to explicit `1 × 1`, `2 × 2` and `4 × 4` matrix computations; the numerical
bounds on the logarithms come from the truncated Taylor series of `log(1 − x)`.
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix

/-! ### General helpers -/

/-- If `1 − Stᵀ St` is positive definite, then so is the pair covariance with identity lag-zero
blocks, `[[1, St], [Stᵀ, 1]]` (Schur complement). -/
theorem examples_gammaF_one_posDef {n : Type*} [Fintype n] [DecidableEq n] (St : Matrix n n ℝ)
    (h : (1 - Stᵀ * St).PosDef) : (gammaF 1 St).PosDef := by
  have hG : gammaF 1 St = fromBlocks 1 St Stᴴ 1 := by
    simp [gammaF, conjTranspose_eq_transpose_of_trivial]
  have hsemi : (gammaF 1 St).PosSemidef := by
    have : Invertible (1 : Matrix n n ℝ) := invertibleOne
    rw [hG, PosDef.one.fromBlocks₁₁ St 1]
    simpa [conjTranspose_eq_transpose_of_trivial] using h.posSemidef
  rw [hsemi.posDef_iff_det_ne_zero, gammaF, det_fromBlocks_one₁₁]
  exact h.det_pos.ne'

/-- A symmetric real matrix indexed by `Fin 1 ⊕ Fin 1` with positive leading entry and positive
determinant is positive definite. -/
theorem examples_posDef_two (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (hA : Aᵀ = A)
    (h1 : 0 < A (Sum.inl 0) (Sum.inl 0))
    (h2 : 0 < A (Sum.inl 0) (Sum.inl 0) * A (Sum.inr 0) (Sum.inr 0) -
      A (Sum.inl 0) (Sum.inr 0) * A (Sum.inl 0) (Sum.inr 0)) :
    A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA
  have hc : A (Sum.inr 0) (Sum.inl 0) = A (Sum.inl 0) (Sum.inr 0) := by
    simpa using congrFun (congrFun hA (Sum.inl 0)) (Sum.inr 0)
  have hx' : x (Sum.inl 0) ≠ 0 ∨ x (Sum.inr 0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hx
    funext i
    rcases i with i | i <;> fin_cases i <;> simp [hcon.1, hcon.2]
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one, Pi.star_apply,
    star_trivial, hc]
  rcases eq_or_ne (x (Sum.inr 0)) 0 with hb | hb
  · have ha : x (Sum.inl 0) ≠ 0 := by tauto
    have hsq : 0 < x (Sum.inl 0) * x (Sum.inl 0) := mul_self_pos.2 ha
    rw [hb]
    nlinarith [mul_pos h1 hsq]
  · have hsq : 0 < x (Sum.inr 0) * x (Sum.inr 0) := mul_self_pos.2 hb
    nlinarith [mul_pos h2 hsq,
      mul_self_nonneg (A (Sum.inl 0) (Sum.inl 0) * x (Sum.inl 0) +
        A (Sum.inl 0) (Sum.inr 0) * x (Sum.inr 0))]

/-- The lag-zero block of the identity is the identity. -/
theorem examples_toBlocks₁₁_one {m n : Type*} [DecidableEq m] [DecidableEq n] :
    (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ).toBlocks₁₁ = 1 := by
  ext i j
  simp [toBlocks₁₁, one_apply]

/-- The second diagonal block of the identity is the identity. -/
theorem examples_toBlocks₂₂_one {m n : Type*} [DecidableEq m] [DecidableEq n] :
    (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ).toBlocks₂₂ = 1 := by
  ext i j
  simp [toBlocks₂₂, one_apply]

/-- Time reversal of a block matrix swaps both block rows and block columns. -/
theorem examples_gammaB_fromBlocks {n : Type*} [Fintype n] [DecidableEq n] (A B C D : Matrix n n ℝ) :
    gammaB (fromBlocks A B C D) = fromBlocks D C B A := by
  simp [gammaB, swapP, fromBlocks_multiply]

/-- Time reversal fixes the identity. -/
theorem examples_gammaB_one {n : Type*} [Fintype n] [DecidableEq n] :
    gammaB (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) = 1 := by
  simp [gammaB, swapP, fromBlocks_multiply]

/-- Exchanging the blocks of `Fin 1 ⊕ Fin 1` fixes the identity. -/
theorem examples_swapXY_one : swapXY (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [swapXY, one_apply]

/-- Gaussian predictive information with `Σ₀ = I` for scalar blocks, in terms of the entries of
the lag covariance. -/
theorem examples_teGauss_one (St : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    teGauss 1 St = (1 / 2 : ℝ) * Real.log
      ((1 - St (Sum.inr 0) (Sum.inr 0) * St (Sum.inr 0) (Sum.inr 0)) /
        (1 - (St (Sum.inl 0) (Sum.inr 0) * St (Sum.inl 0) (Sum.inr 0) +
          St (Sum.inr 0) (Sum.inr 0) * St (Sum.inr 0) (Sum.inr 0)))) := by
  simp only [teGauss, condCov, examples_toBlocks₂₂_one, inv_one, Matrix.mul_one, det_unique]
  simp [toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Signed predictive asymmetry with `Σ₀ = I` for scalar blocks, in terms of the entries
`[[a, b], [c, d]]` of the lag covariance. -/
theorem examples_deltaT_one (St : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (a b c d : ℝ)
    (ha : St (Sum.inl 0) (Sum.inl 0) = a) (hb : St (Sum.inl 0) (Sum.inr 0) = b)
    (hc : St (Sum.inr 0) (Sum.inl 0) = c) (hd : St (Sum.inr 0) (Sum.inr 0) = d) :
    deltaT 1 St = (1 / 2 : ℝ) * Real.log ((1 - d * d) / (1 - (b * b + d * d))) -
      (1 / 2 : ℝ) * Real.log ((1 - a * a) / (1 - (c * c + a * a))) := by
  rw [deltaT, examples_swapXY_one, examples_teGauss_one, examples_teGauss_one]
  simp [swapXY, ha, hb, hc, hd]

/-- `½ log x − ½ log y = ½ log (x / y)` for positive `x`, `y`. -/
theorem examples_half_log_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (1 / 2 : ℝ) * Real.log x - (1 / 2 : ℝ) * Real.log y = (1 / 2 : ℝ) * Real.log (x / y) := by
  rw [Real.log_div hx.ne' hy.ne']
  ring

/-- Numerical bounds `−0.05312 < log(55/58) < −0.05308`. -/
theorem examples_log_55_58_bounds :
    -0.05312 < Real.log (55 / 58) ∧ Real.log (55 / 58) < -0.05308 := by
  have habs : |(3 / 58 : ℝ)| = 3 / 58 := abs_of_pos (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le (x := 3 / 58) (by rw [habs]; norm_num) 4
  rw [habs, show (1 : ℝ) - 3 / 58 = 55 / 58 by norm_num, abs_le] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  constructor <;> norm_num <;> linarith [h.1, h.2]

/-- Numerical bounds `−0.17436 < log(21/25) < −0.17434`. -/
theorem examples_log_21_25_bounds :
    -0.17436 < Real.log (21 / 25) ∧ Real.log (21 / 25) < -0.17434 := by
  have habs : |(4 / 25 : ℝ)| = 4 / 25 := abs_of_pos (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le (x := 4 / 25) (by rw [habs]; norm_num) 8
  rw [habs, show (1 : ℝ) - 4 / 25 = 21 / 25 by norm_num, abs_le] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  constructor <;> norm_num <;> linarith [h.1, h.2]

/-! ### Reversible VAR(1) with nonzero predictive asymmetry -/

/-- For the stationary reversible Gaussian VAR(1) with `Σ₀ = I₂` and symmetric
`M = [[3/5, 3/10], [3/10, 1/5]]`, the innovation covariance `I − M Mᵀ` and the pair covariance are
positive definite, the lag covariance `Mᵀ` is symmetric, and `Δ𝒯 = ½ log(55/58) ≈ −0.02655`. -/
theorem prop_2b_reversible_var_proof :
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      fromBlocks !![3 / 5] !![3 / 10] !![3 / 10] !![1 / 5]
    (1 - M * Mᵀ).PosDef ∧ (gammaF 1 Mᵀ).PosDef ∧ antiPart Mᵀ = 0 ∧
      deltaT 1 Mᵀ = (1 / 2 : ℝ) * Real.log (55 / 58) ∧ |deltaT 1 Mᵀ - (-0.02655)| < 1e-5 := by
  intro M
  have hpd : (1 - M * Mᵀ).PosDef := by
    apply examples_posDef_two
    · simp [Matrix.transpose_sub, Matrix.transpose_mul]
    · simp [M, Matrix.mul_apply, Fintype.sum_sum_type]
      norm_num
    · simp [M, Matrix.mul_apply, Fintype.sum_sum_type]
      norm_num
  have hdT : deltaT 1 Mᵀ = (1 / 2 : ℝ) * Real.log (55 / 58) := by
    rw [examples_deltaT_one Mᵀ (3 / 5) (3 / 10) (3 / 10) (1 / 5) (by simp [M]) (by simp [M])
      (by simp [M]) (by simp [M]), examples_half_log_sub (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hpd, examples_gammaF_one_posDef _ (by simpa using hpd), ?_, hdT, ?_⟩
  · have hMt : Mᵀ = M := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp [M]
    simp [antiPart, hMt]
  · obtain ⟨h1, h2⟩ := examples_log_55_58_bounds
    rw [hdT, abs_lt]
    constructor <;> norm_num <;> linarith

/-! ### Non-identified time-odd decomposition -/

/-- For the stationary VAR(1) with `Σ₀ = I₂` and `M = [[3/5, 3/10], [−3/10, 1/5]]`, the
symmetrized lag covariance gives `Δ𝒯 = 0`, while both the forward lag covariance `Mᵀ` and its
time reversal `M` give `Δ𝒯 = ½ log(55/58)`. -/
theorem prop_2b_nondecomposition_proof :
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      fromBlocks !![3 / 5] !![3 / 10] !![-3 / 10] !![1 / 5]
    (1 - M * Mᵀ).PosDef ∧ (gammaF 1 Mᵀ).PosDef ∧
      deltaT 1 (symPart Mᵀ) = 0 ∧ deltaT 1 Mᵀ = (1 / 2 : ℝ) * Real.log (55 / 58) ∧
      deltaT 1 M = (1 / 2 : ℝ) * Real.log (55 / 58) := by
  intro M
  have hpd : (1 - M * Mᵀ).PosDef := by
    apply examples_posDef_two
    · simp [Matrix.transpose_sub, Matrix.transpose_mul]
    · simp [M, Matrix.mul_apply, Fintype.sum_sum_type]
      norm_num
    · simp [M, Matrix.mul_apply, Fintype.sum_sum_type]
      norm_num
  refine ⟨hpd, examples_gammaF_one_posDef _ (by simpa using hpd), ?_, ?_, ?_⟩
  · rw [examples_deltaT_one (symPart Mᵀ) (3 / 5) 0 0 (1 / 5) (by simp [M, symPart]; norm_num)
      (by simp [M, symPart]; norm_num) (by simp [M, symPart]; norm_num)
      (by simp [M, symPart]; norm_num)]
    norm_num
  · rw [examples_deltaT_one Mᵀ (3 / 5) (-3 / 10) (3 / 10) (1 / 5) (by simp [M]) (by simp [M])
      (by simp [M]) (by simp [M]), examples_half_log_sub (by norm_num) (by norm_num)]
    norm_num
  · rw [examples_deltaT_one M (3 / 5) (3 / 10) (-3 / 10) (1 / 5) (by simp [M]) (by simp [M])
      (by simp [M]) (by simp [M]), examples_half_log_sub (by norm_num) (by norm_num)]
    norm_num

/-! ### Symmetrization removes lagged self-information -/

/-- For the four-dimensional VAR with `Σ₀ = I₄` and lag covariance whose only nonzero block is
the antisymmetric within-`X` block `[[0, 2/5], [−2/5, 0]]`: the pair covariance is positive
definite, `I_self(X) = −log(21/25) ≈ 0.17435`, and after symmetrization the within-`X` lag block
and `I_self(X)` both vanish. -/
theorem prop_2b_isSelf_example_proof :
    let St : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks !![0, 2 / 5; -2 / 5, 0] 0 0 0
    (gammaF 1 St).PosDef ∧ iSelf 1 St = -Real.log (21 / 25) ∧
      |iSelf 1 St - 0.17435| < 1e-5 ∧ (symPart St).toBlocks₁₁ = 0 ∧ iSelf 1 (symPart St) = 0 := by
  intro St
  have hsym : symPart St = 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [St, symPart] <;> norm_num
  have hdiag : 1 - Stᵀ * St = diagonal (Sum.elim (fun _ => (21 / 25 : ℝ)) (fun _ => 1)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [St, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, one_apply] <;> norm_num
  have hcond : (condCov (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).toBlocks₁₁
      St.toBlocks₁₁).det = (21 / 25) ^ 2 := by
    rw [examples_toBlocks₁₁_one, condCov, inv_one, Matrix.mul_one, det_fin_two]
    simp [St, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hI : iSelf 1 St = -Real.log (21 / 25) := by
    rw [iSelf, hcond, examples_toBlocks₁₁_one, det_one, Real.log_div one_ne_zero (by norm_num),
      Real.log_one, Real.log_pow]
    push_cast
    ring
  have hzero : (0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).toBlocks₁₁ = 0 := by
    ext i j
    simp [toBlocks₁₁]
  refine ⟨examples_gammaF_one_posDef _ ?_, hI, ?_, by rw [hsym, hzero], ?_⟩
  · rw [hdiag, posDef_diagonal_iff]
    intro i
    rcases i with i | i <;> norm_num
  · obtain ⟨h1, h2⟩ := examples_log_21_25_bounds
    rw [hI, abs_lt]
    constructor <;> norm_num <;> linarith
  · rw [hsym, iSelf, hzero, examples_toBlocks₁₁_one]
    simp [condCov]

/-! ### Pointwise independence without trajectory independence -/

/-- With `X₀ = A`, `Y₀ = B`, `X₁ = ½B + (√3/2)E`, `Y₁ = −½A + (√3/2)F` for independent standard
normals `A, B, E, F`, the pair covariance is `C Cᵀ = Γ_f` with `Σ₀ = I` and
`Σ₁ = [[0, −½], [½, 0]]`; it is positive definite with pair asymmetry `4/3`, while a single
neuron with zero lag covariance has pair asymmetry `0`. -/
theorem prop_1d_pointwise_counterexample_proof :
    let C : Matrix (Fin 2 ⊕ Fin 2) (Fin 4) ℝ :=
      Matrix.fromRows !![1, 0, 0, 0; 0, 1, 0, 0]
        !![0, 1 / 2, Real.sqrt 3 / 2, 0; -1 / 2, 0, 0, Real.sqrt 3 / 2]
    let S1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1 / 2; 1 / 2, 0]
    C * Cᵀ = gammaF 1 S1 ∧ (gammaF 1 S1).PosDef ∧ pairAsym 1 S1 = 4 / 3 ∧
      pairAsym (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 0 := by
  intro C S1
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hCC : C * Cᵀ = gammaF 1 S1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [C, S1, gammaF, Matrix.mul_apply, Fin.sum_univ_four, one_apply] <;> nlinarith [h3]
  have hdiag : 1 - S1ᵀ * S1 = diagonal (fun _ => (3 / 4 : ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S1, Matrix.mul_apply, Fin.sum_univ_two, one_apply] <;> norm_num
  have hinv : (gammaB (gammaF 1 S1))⁻¹ = (4 / 3 : ℝ) • gammaF 1 S1 := by
    apply Matrix.inv_eq_right_inv
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [examples_gammaB_fromBlocks, gammaF, S1, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, one_apply] <;> norm_num
  refine ⟨hCC, examples_gammaF_one_posDef _ ?_, ?_, ?_⟩
  · rw [hdiag, posDef_diagonal_iff]
    intro i
    norm_num
  · rw [pairAsym, hinv]
    simp [gammaF, S1, trace, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      one_apply]
    norm_num
  · simp [pairAsym, gammaF, examples_gammaB_one]

end SpikingTimeAsymmetry

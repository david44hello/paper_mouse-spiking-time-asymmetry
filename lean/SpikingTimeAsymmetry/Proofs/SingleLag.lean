-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Defs
public import SpikingTimeAsymmetry.Proofs.PairAlgebra
public import SpikingTimeAsymmetry.Proofs.OrnsteinUhlenbeck
public import SpikingTimeAsymmetry.Proofs.Examples
public import Mathlib.RingTheory.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Vanishing asymmetry at one lag without detailed balance

For the two-dimensional stationary Ornstein–Uhlenbeck process with `Σ₀ = D = I` and drift
`A = [[-1, -π], [π, -1]]`, the lag covariance is `exp(τAᵀ) = e^{-τ} [[cos πτ, sin πτ], [-sin πτ, cos πτ]]`.
It is symmetric at `τ = 1` and antisymmetric at `τ = 1/2`. The exponential is computed by the
representation of complex numbers as real `2 × 2` matrices.
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix

/-- The exponential of `[[a, b], [-b, a]]` is `e^a [[cos b, sin b], [-sin b, cos b]]`. -/
theorem singleLag_exp (a b : ℝ) :
    NormedSpace.exp (!![a, b; -b, a] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.exp a * Real.cos b, Real.exp a * Real.sin b;
        -(Real.exp a * Real.sin b), Real.exp a * Real.cos b] := by
  open scoped Matrix.Norms.Operator in
  have hcont : Continuous (Algebra.leftMulMatrix Complex.basisOneI) :=
    (Algebra.leftMulMatrix Complex.basisOneI).toLinearMap.continuous_of_finiteDimensional
  have hmat : ∀ x y : ℝ, Algebra.leftMulMatrix Complex.basisOneI (⟨x, -y⟩ : ℂ) =
      !![x, y; -y, x] := fun x y => by
    rw [Algebra.leftMulMatrix_complex]
    simp
  have h := NormedSpace.map_exp (Algebra.leftMulMatrix Complex.basisOneI) hcont (⟨a, -b⟩ : ℂ)
  rw [hmat, ← Complex.exp_eq_exp_ℂ] at h
  refine h.symm.trans ?_
  have he : Complex.exp (⟨a, -b⟩ : ℂ) = ⟨Real.exp a * Real.cos b, -(Real.exp a * Real.sin b)⟩ := by
    apply Complex.ext
    · rw [Complex.exp_re]; simp
    · rw [Complex.exp_im]; simp
  rw [he, hmat]

/-- The lag covariance of the example. -/
theorem singleLag_lagCov (τ : ℝ) :
    ouLagCov (!![-1, -Real.pi; Real.pi, -1] : Matrix (Fin 2) (Fin 2) ℝ) 1 τ =
      !![Real.exp (-τ) * Real.cos (Real.pi * τ), Real.exp (-τ) * Real.sin (Real.pi * τ);
        -(Real.exp (-τ) * Real.sin (Real.pi * τ)), Real.exp (-τ) * Real.cos (Real.pi * τ)] := by
  have h : τ • (!![-1, -Real.pi; Real.pi, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      !![-τ, Real.pi * τ; -(Real.pi * τ), -τ] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [ouLagCov, Matrix.one_mul, h, singleLag_exp]

/-- `Γ_f ≻ 0` for `Σ₀ = I` and a lag block with `XᵀX = r I`, `r < 1`. -/
theorem singleLag_gammaF_posDef (X : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) (hr : r < 1)
    (hX : Xᵀ * X = r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) : (gammaF 1 X).PosDef := by
  refine examples_gammaF_one_posDef X ?_
  have h : (1 : Matrix (Fin 2) (Fin 2) ℝ) - Xᵀ * X = (1 - r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hX, sub_smul, one_smul]
  rw [h]
  exact Matrix.PosDef.one.smul (sub_pos.mpr hr)

/-- Proposition 1(a), remark on a single lag. -/
theorem prop_1a_single_lag_remark_proof :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -Real.pi; Real.pi, -1]
    A * 1 + 1 * Aᵀ = -(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∀ τ, 0 < τ → (gammaF 1 (ouLagCov A 1 τ)).PosDef) ∧
      antiPart (ouLagCov A 1 1) = 0 ∧ pairAsym 1 (ouLagCov A 1 1) = 0 ∧
      antiPart (ouLagCov A 1 (1 / 2)) ≠ 0 ∧ 0 < pairAsym 1 (ouLagCov A 1 (1 / 2)) := by
  intro A
  have hpos : ∀ τ, 0 < τ → (gammaF 1 (ouLagCov A 1 τ)).PosDef := fun τ hτ => by
    refine singleLag_gammaF_posDef _ (Real.exp (-τ) ^ 2) ?_ ?_
    · have h1 : Real.exp (-τ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have h2 := Real.exp_pos (-τ)
      nlinarith
    · rw [singleLag_lagCov]
      have h := Real.sin_sq_add_cos_sq (Real.pi * τ)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination (Real.exp (-τ)) ^ 2 * h | ring
  have h1 : antiPart (ouLagCov A 1 1) = 0 := by
    rw [singleLag_lagCov]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [antiPart]
  have h2 : antiPart (ouLagCov A 1 (1 / 2)) ≠ 0 := by
    rw [singleLag_lagCov]
    intro h
    have h01 : (1 / 2 : ℝ) * (Real.exp (-(1 / 2)) * Real.sin (Real.pi * (1 / 2)) -
        -(Real.exp (-(1 / 2)) * Real.sin (Real.pi * (1 / 2)))) = 0 := congrFun (congrFun h 0) 1
    have hs : Real.sin (Real.pi * (1 / 2)) = 1 := by
      rw [mul_one_div, Real.sin_pi_div_two]
    rw [hs] at h01
    have he := Real.exp_pos (-(1 / 2 : ℝ))
    linarith
  refine ⟨?_, hpos, h1, ?_, h2, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  · exact (prop_1a_eq_zero_iff_proof 1 _ (hpos 1 one_pos)).mpr h1
  · refine lt_of_le_of_ne (prop_1a_nonneg_proof 1 _ (hpos _ (by norm_num))) fun h => h2 ?_
    exact (prop_1a_eq_zero_iff_proof 1 _ (hpos _ (by norm_num))).mp h.symm

end SpikingTimeAsymmetry

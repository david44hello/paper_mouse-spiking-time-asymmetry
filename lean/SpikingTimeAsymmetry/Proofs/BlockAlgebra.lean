-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Defs.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# Block algebra of pair covariances

Algebraic identities for the block swap `P = [[0, I], [I, 0]]` acting on pair covariances
`Γ_f = [[Σ₀, Σ_τ], [Σ_τᵀ, Σ₀]]`:

* `P² = I`, hence `(P G P)⁻¹ = P G⁻¹ P` for every square matrix `G`, so `M = (P G P)⁻¹ − G⁻¹`
  is `P`-odd and `Tr(M H) = 0` for every swap-invariant `H`;
* `P Γ_f(Σ₀, Σ_τ) P = Γ_f(Σ₀, Σ_τᵀ)`, which is positive definite whenever `Γ_f` is;
* for block-diagonal `Σ₀` and `Σ_τ`, reindexing `(X ⊕ Y) ⊕ (X ⊕ Y)` as `(X ⊕ X) ⊕ (Y ⊕ Y)` makes
  both pair covariances block diagonal, so the pair divergence is additive;
* block identities for the symmetric part of a lag matrix and for the signed predictive
  asymmetry under exchange of the two blocks.
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix

section Swap

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `P² = I`. -/
theorem blockAlg_swapP_mul_self : (swapP : Matrix (n ⊕ n) (n ⊕ n) ℝ) * swapP = 1 := by
  simp [swapP, fromBlocks_multiply, fromBlocks_one]

/-- `P⁻¹ = P`. -/
theorem blockAlg_swapP_inv : (swapP : Matrix (n ⊕ n) (n ⊕ n) ℝ)⁻¹ = swapP :=
  inv_eq_left_inv blockAlg_swapP_mul_self

omit [Fintype n] in
/-- `Pᴴ = P`. -/
theorem blockAlg_swapP_conjTranspose : (swapP : Matrix (n ⊕ n) (n ⊕ n) ℝ)ᴴ = swapP := by
  simp [swapP, fromBlocks_transpose]

/-- `P` is invertible. -/
theorem blockAlg_swapP_isUnit : IsUnit (swapP : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
  ⟨⟨swapP, swapP, blockAlg_swapP_mul_self, blockAlg_swapP_mul_self⟩, rfl⟩

/-- `(P G P)⁻¹ = P G⁻¹ P`, with no invertibility hypothesis on `G`. -/
theorem blockAlg_gammaB_inv (G : Matrix (n ⊕ n) (n ⊕ n) ℝ) : (gammaB G)⁻¹ = gammaB G⁻¹ := by
  simp only [gammaB, Matrix.mul_inv_rev, blockAlg_swapP_inv, mul_assoc]

/-- `P (P A P) P = A`. -/
theorem blockAlg_gammaB_gammaB (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) : gammaB (gammaB A) = A := by
  have hP := (blockAlg_swapP_mul_self : (swapP : Matrix (n ⊕ n) (n ⊕ n) ℝ) * swapP = 1)
  calc gammaB (gammaB A) = (swapP * swapP) * A * (swapP * swapP) := by
        simp only [gammaB, mul_assoc]
    _ = A := by rw [hP, one_mul, mul_one]

/-- `P Γ_f(Σ₀, Σ_τ) P = Γ_f(Σ₀, Σ_τᵀ)`. -/
theorem blockAlg_gammaB_gammaF (S0 St : Matrix n n ℝ) : gammaB (gammaF S0 St) = gammaF S0 Stᵀ := by
  simp [gammaB, gammaF, swapP, fromBlocks_multiply]

/-- `P G P` is positive definite whenever `G` is. -/
theorem blockAlg_posDef_gammaB {G : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hG : G.PosDef) : (gammaB G).PosDef := by
  have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := G) blockAlg_swapP_isUnit).mpr hG
  rwa [star_eq_conjTranspose, blockAlg_swapP_conjTranspose] at h

/-- `Γ_f(Σ₀, Σ_τᵀ)` is positive definite whenever `Γ_f(Σ₀, Σ_τ)` is. -/
theorem blockAlg_posDef_gammaF_transpose {S0 St : Matrix n n ℝ} (h : (gammaF S0 St).PosDef) :
    (gammaF S0 Stᵀ).PosDef := by
  rw [← blockAlg_gammaB_gammaF]
  exact blockAlg_posDef_gammaB h

end Swap

/-! ### Proposition 1(c): parity of `M` -/

section Parity

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem prop_1c_parity_proof (G H : Matrix (n ⊕ n) (n ⊕ n) ℝ) (_hG : IsUnit G.det)
    (hH : gammaB H = H) :
    gammaB (mOdd G) = -mOdd G ∧ (mOdd G * H).trace = 0 := by
  have hodd : gammaB (mOdd G) = -mOdd G := by
    have hsub : gammaB (mOdd G) = gammaB (gammaB G⁻¹) - gammaB G⁻¹ := by
      rw [mOdd, blockAlg_gammaB_inv]
      simp only [gammaB, mul_sub, sub_mul]
    rw [hsub, blockAlg_gammaB_gammaB, mOdd, blockAlg_gammaB_inv, neg_sub]
  refine ⟨hodd, ?_⟩
  set M := mOdd G
  have hHP : swapP * H * swapP = H := hH
  have hcyc : (M * H).trace = -(M * H).trace := by
    calc (M * H).trace = (M * (swapP * H * swapP)).trace := by rw [hHP]
      _ = ((M * swapP * H) * swapP).trace := by simp only [mul_assoc]
      _ = (swapP * (M * swapP * H)).trace := trace_mul_comm _ _
      _ = (gammaB M * H).trace := by simp only [gammaB, mul_assoc]
      _ = -(M * H).trace := by rw [hodd, neg_mul, trace_neg]
  linarith

end Parity

/-! ### Proposition 2(a): additivity under a product pair law -/

section Additive

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The trace is invariant under reindexing by an equivalence. -/
theorem blockAlg_trace_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℝ)
    (e : κ ≃ ι) : (A.submatrix e e).trace = A.trace := by
  simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp e (fun i => A i i)

/-- The trace of a block matrix is the sum of the traces of its diagonal blocks. -/
theorem blockAlg_trace_fromBlocks {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℝ)
    (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [trace, Fintype.sum_sum_type]

/-- The inverse of a block-diagonal matrix with invertible diagonal blocks. -/
theorem blockAlg_inv_fromBlocks_diag {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (D : Matrix κ κ ℝ) (hA : IsUnit A.det)
    (hD : IsUnit D.det) :
    (fromBlocks A 0 0 D)⁻¹ = fromBlocks A⁻¹ 0 0 D⁻¹ := by
  apply inv_eq_left_inv
  rw [fromBlocks_multiply]
  simp [nonsing_inv_mul _ hA, nonsing_inv_mul _ hD, fromBlocks_one]

/-- Subtracting the identity commutes with reindexing by an equivalence. -/
theorem blockAlg_submatrix_sub_one {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (X : Matrix ι ι ℝ)
    (e : κ ≃ ι) : (X - 1).submatrix e e = X.submatrix e e - 1 := by
  rw [← submatrix_one_equiv e]
  rfl

/-- `diag(A, D) − I = diag(A − I, D − I)`. -/
theorem blockAlg_fromBlocks_diag_sub_one {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (D : Matrix κ κ ℝ) :
    fromBlocks A 0 0 D - 1 = fromBlocks (A - 1) 0 0 (D - 1) := by
  calc fromBlocks A 0 0 D - 1 = fromBlocks A 0 0 D - fromBlocks 1 0 0 1 := by
        rw [fromBlocks_one]
    _ = fromBlocks (A - 1) 0 0 (D - 1) := by
        ext (i | i) (j | j) <;> simp [one_apply]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- Reindexing a pair covariance of block-diagonal `Σ₀`, `Σ_τ` gives a block-diagonal matrix
whose blocks are the pair covariances of the two blocks. -/
theorem blockAlg_submatrix_gammaF (S0X StX : Matrix m m ℝ) (S0Y StY : Matrix n n ℝ) :
    (gammaF (fromBlocks S0X 0 0 S0Y) (fromBlocks StX 0 0 StY)).submatrix
        (Equiv.sumSumSumComm m m n n) (Equiv.sumSumSumComm m m n n) =
      fromBlocks (gammaF S0X StX) 0 0 (gammaF S0Y StY) := by
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;> simp [gammaF]

/-- `Γ_b⁻¹ Γ_f − I` for block-diagonal `Σ₀`, `Σ_τ`, after reindexing. -/
theorem blockAlg_submatrix_pairMatrix (S0X StX : Matrix m m ℝ) (S0Y StY : Matrix n n ℝ)
    (hX : (gammaF S0X StX).PosDef) (hY : (gammaF S0Y StY).PosDef) :
    ((gammaF (fromBlocks S0X 0 0 S0Y) (fromBlocks StX 0 0 StY)ᵀ)⁻¹ *
          gammaF (fromBlocks S0X 0 0 S0Y) (fromBlocks StX 0 0 StY) - 1).submatrix
        (Equiv.sumSumSumComm m m n n) (Equiv.sumSumSumComm m m n n) =
      fromBlocks ((gammaF S0X StXᵀ)⁻¹ * gammaF S0X StX - 1) 0 0
        ((gammaF S0Y StYᵀ)⁻¹ * gammaF S0Y StY - 1) := by
  set e := Equiv.sumSumSumComm m m n n
  have hXu : IsUnit (gammaF S0X StXᵀ).det :=
    (isUnit_iff_isUnit_det _).mp (blockAlg_posDef_gammaF_transpose hX).isUnit
  have hYu : IsUnit (gammaF S0Y StYᵀ).det :=
    (isUnit_iff_isUnit_det _).mp (blockAlg_posDef_gammaF_transpose hY).isUnit
  have htr : (fromBlocks StX 0 0 StY)ᵀ = fromBlocks StXᵀ 0 0 StYᵀ := by
    rw [fromBlocks_transpose, transpose_zero, transpose_zero]
  rw [blockAlg_submatrix_sub_one, ← submatrix_mul_equiv _ _ e e e,
    ← inv_submatrix_equiv, htr, blockAlg_submatrix_gammaF, blockAlg_submatrix_gammaF,
    blockAlg_inv_fromBlocks_diag _ _ hXu hYu, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  exact blockAlg_fromBlocks_diag_sub_one _ _

theorem prop_2a_additive_proof (S0X StX : Matrix m m ℝ) (S0Y StY : Matrix n n ℝ)
    (hX : (gammaF S0X StX).PosDef) (hY : (gammaF S0Y StY).PosDef) :
    pairAsym (fromBlocks S0X 0 0 S0Y) (fromBlocks StX 0 0 StY) =
      pairAsym S0X StX + pairAsym S0Y StY := by
  simp only [pairAsym, blockAlg_gammaB_gammaF]
  rw [← blockAlg_trace_submatrix_equiv _ (Equiv.sumSumSumComm m m n n),
    blockAlg_submatrix_pairMatrix S0X StX S0Y StY hX hY, blockAlg_trace_fromBlocks, mul_add]

end Additive

/-! ### Proposition 2(b) -/

section Prop2b

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

set_option linter.unusedSectionVars false in
theorem prop_2b_qXY_zero_proof (St : Matrix (m ⊕ n) (m ⊕ n) ℝ) (h : Stᵀ = St) :
    qXY St = 0 := by
  ext i j
  have hij : St (Sum.inr j) (Sum.inl i) = St (Sum.inl i) (Sum.inr j) := by
    simpa using congrFun (congrFun h (Sum.inl i)) (Sum.inr j)
  simp [qXY, toBlocks₁₂, toBlocks₂₁, hij]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- Exchanging the two blocks twice is the identity. -/
theorem blockAlg_swapXY_swapXY (S : Matrix (m ⊕ n) (m ⊕ n) ℝ) : swapXY (swapXY S) = S := by
  ext (i | i) (j | j) <;> simp [swapXY]

theorem prop_2b_deltaT_antisymm_proof (S0 St : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    deltaT (swapXY S0) (swapXY St) = -deltaT S0 St := by
  simp only [deltaT, blockAlg_swapXY_swapXY, neg_sub]

theorem prop_2b_gammaRev_proof (S0 St : Matrix (m ⊕ n) (m ⊕ n) ℝ) (h : (gammaF S0 St).PosDef) :
    gammaRev (gammaF S0 St) = gammaF S0 (symPart St) ∧ (gammaRev (gammaF S0 St)).PosDef ∧
      antiPart (symPart St) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gammaRev, blockAlg_gammaB_gammaF]
    ext (i | i) (j | j) <;> simp [gammaF, symPart] <;> ring
  · rw [gammaRev]
    exact (h.add (blockAlg_posDef_gammaB h)).smul (by norm_num)
  · ext i j
    simp [antiPart, symPart]
    ring

set_option linter.unusedSectionVars false in
theorem prop_2b_gammaRev_blocks_proof (St : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    (symPart St).toBlocks₁₁ = symPart St.toBlocks₁₁ ∧
    (symPart St).toBlocks₂₂ = symPart St.toBlocks₂₂ ∧
    (symPart St).toBlocks₁₂ = (1 / 2 : ℝ) • (St.toBlocks₁₂ + St.toBlocks₂₁ᵀ) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> simp [symPart, toBlocks₁₁, toBlocks₂₂, toBlocks₁₂, toBlocks₂₁]

end Prop2b

end SpikingTimeAsymmetry

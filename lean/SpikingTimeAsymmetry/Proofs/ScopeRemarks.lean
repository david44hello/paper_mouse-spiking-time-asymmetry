-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Defs
public import SpikingTimeAsymmetry.Proofs.PairAlgebra
public import SpikingTimeAsymmetry.Proofs.Probability
public import SpikingTimeAsymmetry.Proofs.PeriodicPath
public import SpikingTimeAsymmetry.Proofs.Examples
public import SpikingTimeAsymmetry.Proofs.OUDecay
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Conditions and limits of the estimators

* A uniform lower eigenvalue bound on the assembled fitted covariance makes the entries of `M` bounded.
* Reversal invariance of a half and a reversal-equivariant fit give a swap-invariant expected fit.
* Swap-invariance of one half alone is not enough, and a ridge on the marginal block alone does not
  exclude a singular assembled matrix.
* Copying one draw into every trial, pooled covariances, and all lags of a symmetric VAR(1).
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix MeasureTheory ProbabilityTheory

section Fits

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `G - c I` is positive semidefinite, `c > 0`, the entries of `G⁻¹` are at most `1/c`. -/
theorem scope_inv_entry_le {m : Type*} [Fintype m] [DecidableEq m] {G : Matrix m m ℝ} {c : ℝ}
    (hc : 0 < c) (h : (G - c • (1 : Matrix m m ℝ)).PosSemidef) (i j : m) : |G⁻¹ i j| ≤ 1 / c := by
  have hG : G.PosDef := by
    have h1 : G = (G - c • (1 : Matrix m m ℝ)) + c • (1 : Matrix m m ℝ) := by abel
    rw [h1]
    exact PosDef.posSemidef_add h (PosDef.one.smul hc)
  have hu : IsUnit G.det := hG.det_pos.ne'.isUnit
  set v : m → ℝ := fun k => G⁻¹ k j with hv
  have hGv : G *ᵥ v = Pi.single j 1 := by
    ext k
    change (G * G⁻¹) k j = _
    rw [mul_nonsing_inv G hu, Matrix.one_apply, Pi.single_apply]
  have h1 : c * ∑ k, v k ^ 2 ≤ v j := by
    have h2 := h.dotProduct_mulVec_nonneg v
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, hGv, dotProduct_sub,
      dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at h2
    have h3 : v ⬝ᵥ v = ∑ k, v k ^ 2 := by simp only [dotProduct, sq]
    rw [h3] at h2
    linarith
  have hle : ∀ k, v k ^ 2 ≤ ∑ k, v k ^ 2 := fun k =>
    Finset.single_le_sum (f := fun k => v k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have hj0 : 0 ≤ v j := le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h1
  have hj1 : c * v j ≤ 1 := by
    rcases hj0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have h4 : c * v j ^ 2 ≤ v j := le_trans (mul_le_mul_of_nonneg_left (hle j) hc.le) h1
      have h5 : (c * v j) * v j ≤ 1 * v j := by linarith [sq (v j), mul_assoc c (v j) (v j)]
      exact le_of_mul_le_mul_right h5 h0
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have h6 : c * v i ^ 2 ≤ v j := le_trans (mul_le_mul_of_nonneg_left (hle i) hc.le) h1
  have h7 : c ^ 2 * v i ^ 2 ≤ 1 := by nlinarith
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  change v i ^ 2 * c ^ 2 ≤ 1
  linarith

/-- Entries of `(P G P)⁻¹` are entries of `G⁻¹` with both indices swapped. -/
theorem scope_gammaB_inv (G : Matrix (n ⊕ n) (n ⊕ n) ℝ) (i j : n ⊕ n) :
    (gammaB G)⁻¹ i j = G⁻¹ i.swap j.swap := by
  have h : (gammaB G)⁻¹ = gammaB G⁻¹ := by
    simp only [gammaB, Matrix.mul_inv_rev, probability_swapP_inv, Matrix.mul_assoc]
  rw [h, probability_gammaB_apply]

/-- Proposition 1(c): a uniform lower eigenvalue bound gives the integrability of `M`. -/
theorem prop_1c_integrable_of_lower_bound_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : Ω → Matrix (n ⊕ n) (n ⊕ n) ℝ) (hG : Measurable G) (c : ℝ)
    (hc : 0 < c) (hlow : ∀ᵐ ω ∂μ, (G ω - c • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)).PosSemidef)
    (i j : n ⊕ n) : Integrable (fun ω => mOdd (G ω) i j) μ := by
  refine Integrable.of_bound ((probability_measurable_mOdd_apply i j).comp hG).aestronglyMeasurable
    (1 / c + 1 / c) ?_
  filter_upwards [hlow] with ω hω
  rw [Real.norm_eq_abs, mOdd, Matrix.sub_apply, scope_gammaB_inv]
  exact (abs_sub _ _).trans (add_le_add (scope_inv_entry_le hc hω _ _) (scope_inv_entry_le hc hω _ _))

/-- Proposition 1(c): reversal invariance of a half gives a swap-invariant expected fit. -/
theorem prop_1c_swap_of_reversal_proof {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Ω → β) (hr : Measurable r) (rev : β → β)
    (hrev : Measurable rev)
    (hinv : μ.map (fun ω => rev (r ω)) = μ.map r) (fit : β → Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (hfit : Measurable fit) (_hint : ∀ i j, Integrable (fun ω => fit (r ω) i j) μ)
    (hequiv : ∀ x, fit (rev x) = gammaB (fit x)) :
    gammaB (Matrix.of fun i j => ∫ ω, fit (r ω) i j ∂μ) =
      Matrix.of fun i j => ∫ ω, fit (r ω) i j ∂μ := by
  ext i j
  rw [probability_gammaB_apply]
  simp only [Matrix.of_apply]
  have hm : Measurable fun x => fit x i j := hfit.eval_matrix
  calc ∫ ω, fit (r ω) i.swap j.swap ∂μ = ∫ ω, fit (rev (r ω)) i j ∂μ := by
        simp only [hequiv, probability_gammaB_apply]
    _ = ∫ x, fit x i j ∂(μ.map fun ω => rev (r ω)) :=
        (integral_map (hrev.comp hr).aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ ω, fit (r ω) i j ∂μ := by
        rw [hinv, integral_map hr.aemeasurable hm.aestronglyMeasurable]

end Fits

/-- Proposition 1(c): the fit with separate endpoint centering is reversal-equivariant. -/
theorem prop_1c_centering_equivariant_proof (b : Fin 3 → Fin 2 → ℝ) :
    trialFit (fun t => b (Fin.rev t)) = gammaB (trialFit b) := by
  have h0 : Fin.rev (0 : Fin 3) = 2 := rfl
  have h1 : Fin.rev (1 : Fin 3) = 1 := rfl
  have h2 : Fin.rev (2 : Fin 3) = 0 := rfl
  simp only [trialFit, periodicPath_gammaB_gammaF, h0, h1, h2]
  congr 1 <;> ext i j <;> simp [vecMulVec_apply] <;> ring

section OneHalf

/-- The pair covariance with `Σ₀ = I` and lag block `x [[0, 1], [-1, 0]]`. -/
theorem scope_rot_form (x : ℝ) : (gammaF 1 (x • !![0, 1; -1, 0]) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      fromBlocks !![1, 0; 0, 1] !![0, x; -x, 0] !![0, -x; x, 0] !![1, 0; 0, 1] := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp [gammaF]

/-- Its `P`-odd matrix. -/
theorem scope_rot_mOdd (x : ℝ) (hx : 1 - x ^ 2 ≠ 0) : mOdd (gammaF 1 (x • !![0, 1; -1, 0]) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      fromBlocks 0 !![0, 2 * x / (1 - x ^ 2); -(2 * x / (1 - x ^ 2)), 0]
        !![0, -(2 * x / (1 - x ^ 2)); 2 * x / (1 - x ^ 2), 0] 0 := by
  have hinv : ∀ y : ℝ, 1 - y ^ 2 ≠ 0 → (gammaF 1 (y • !![0, 1; -1, 0]) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)⁻¹ =
        fromBlocks !![1 / (1 - y ^ 2), 0; 0, 1 / (1 - y ^ 2)] !![0, -(y / (1 - y ^ 2)); y / (1 - y ^ 2), 0]
          !![0, y / (1 - y ^ 2); -(y / (1 - y ^ 2)), 0] !![1 / (1 - y ^ 2), 0; 0, 1 / (1 - y ^ 2)] := by
    intro y hy
    apply inv_eq_right_inv
    rw [scope_rot_form, fromBlocks_multiply, ← fromBlocks_one, one_fin_two, periodicPath_zero_fin_two]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  have hT : (x • !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = (-x) • !![0, 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hx' : 1 - (-x) ^ 2 ≠ 0 := by rwa [neg_sq]
  rw [mOdd, periodicPath_gammaB_gammaF, hT, hinv x hx, hinv (-x) hx', neg_sq]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The split-half log-likelihood ratio of two such matrices. -/
theorem scope_rot_cvLLR (x y : ℝ) (hx : 1 - x ^ 2 ≠ 0) (hy : 1 - y ^ 2 ≠ 0) :
    cvLLR (gammaF 1 (x • !![0, 1; -1, 0]) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
      (gammaF 1 (y • !![0, 1; -1, 0])) = 2 * x * y * (1 / (1 - x ^ 2) + 1 / (1 - y ^ 2)) := by
  rw [cvLLR, scope_rot_mOdd x hx, scope_rot_mOdd y hy, scope_rot_form, scope_rot_form,
    fromBlocks_multiply, fromBlocks_multiply, periodicPath_trace_fromBlocks,
    periodicPath_trace_fromBlocks]
  simp [Matrix.trace_fin_two]
  field_simp
  ring

/-- Such a matrix is positive definite for `x² < 1`. -/
theorem scope_rot_posDef (x : ℝ) (hx : x ^ 2 < 1) : (gammaF 1 (x • !![0, 1; -1, 0]) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).PosDef := by
  refine examples_gammaF_one_posDef _ ?_
  have h : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (x • !![0, 1; -1, 0])ᵀ * (x • !![0, 1; -1, 0]) =
      (1 - x ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [h]
  exact PosDef.one.smul (sub_pos.mpr hx)

/-- Proposition 1(c): swap-invariance of the expected fit of one half alone is not enough. -/
theorem prop_1c_single_half_insufficient_proof :
    let fitted : ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fun x => gammaF 1 (x • !![0, 1; -1, 0])
    let GA := fitted (1 / 2)
    let GB : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      ![fitted (1 / 2), fitted (-1 / 4), fitted (-1 / 4)]
    GA.PosDef ∧ (∀ k, (GB k).PosDef) ∧
      gammaB ((1 / 3 : ℝ) • ∑ k, GB k) = (1 / 3 : ℝ) • ∑ k, GB k ∧
      (1 / 3 : ℝ) * ∑ k, cvLLR GA (GB k) = 2 / 45 := by
  intro fitted GA GB
  refine ⟨scope_rot_posDef _ (by norm_num), fun k => ?_, ?_, ?_⟩
  · fin_cases k
    · exact scope_rot_posDef (1 / 2) (by norm_num)
    · exact scope_rot_posDef (-1 / 4) (by norm_num)
    · exact scope_rot_posDef (-1 / 4) (by norm_num)
  · have h : (1 / 3 : ℝ) • ∑ k, GB k = 1 := by
      rw [Fin.sum_univ_three]
      change (1 / 3 : ℝ) • (gammaF 1 ((1 / 2 : ℝ) • !![0, 1; -1, 0]) +
        gammaF 1 ((-1 / 4 : ℝ) • !![0, 1; -1, 0]) + gammaF 1 ((-1 / 4 : ℝ) • !![0, 1; -1, 0])) = 1
      rw [scope_rot_form, scope_rot_form, ← fromBlocks_one, one_fin_two, periodicPath_zero_fin_two]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [h, gammaB, Matrix.mul_one, probability_swapP_mul_self]
  · rw [Fin.sum_univ_three]
    change (1 / 3 : ℝ) * (cvLLR (gammaF 1 ((1 / 2 : ℝ) • !![0, 1; -1, 0])) (gammaF 1 ((1 / 2 : ℝ) • !![0, 1; -1, 0])) +
      cvLLR (gammaF 1 ((1 / 2 : ℝ) • !![0, 1; -1, 0])) (gammaF 1 ((-1 / 4 : ℝ) • !![0, 1; -1, 0])) +
      cvLLR (gammaF 1 ((1 / 2 : ℝ) • !![0, 1; -1, 0])) (gammaF 1 ((-1 / 4 : ℝ) • !![0, 1; -1, 0]))) = 2 / 45
    rw [scope_rot_cvLLR _ _ (by norm_num) (by norm_num), scope_rot_cvLLR _ _ (by norm_num) (by norm_num)]
    norm_num

/-- Proposition 1(c): a ridge on the marginal block alone does not exclude a singular fit. -/
theorem prop_1c_ridge_insufficient_proof (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : Fin 2 → ℝ,
      ((1 / 2 : ℝ) • (vecMulVec a a + vecMulVec b b) + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      (gammaF ((1 / 2 : ℝ) • (vecMulVec a a + vecMulVec b b) + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (vecMulVec a b)).det = 0 := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * s = 2 * ε := ⟨Real.sqrt (2 * ε), Real.mul_self_sqrt (by positivity)⟩
  have h0 : (1 / 2 : ℝ) • (vecMulVec ![s, 0] ![s, 0] + vecMulVec ![0, s] ![0, s]) + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (2 * ε) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith [hs]
  refine ⟨![s, 0], ![0, s], ?_, ?_⟩
  · rw [h0]
    exact PosDef.one.smul (by positivity)
  · rw [h0]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨Sum.elim ![1, 0] ![0, -1], fun h => ?_, ?_⟩
    · have := congrFun h (Sum.inl 0)
      simp at this
    · ext i
      rcases i with i | i <;> fin_cases i <;>
        simp [gammaF, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, hs]

end OneHalf

section OUPair

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `uᵀ exp(tA) S0 exp(tAᵀ) u` is strictly decreasing in `t` for `u ≠ 0`. -/
theorem scope_sandwich_strictAnti (A D S0 : Matrix n n ℝ) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) {u : n → ℝ} (hu : u ≠ 0) :
    StrictAnti fun t : ℝ => u ⬝ᵥ ((NormedSpace.exp (t • A) * S0 * NormedSpace.exp (t • Aᵀ)) *ᵥ u) := by
  have hquad : ∀ M : Matrix n n ℝ, u ⬝ᵥ (M *ᵥ u) = ∑ i, ∑ j, u i * (M i j * u j) := fun M => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => u ⬝ᵥ ((NormedSpace.exp (t • A) * S0 * NormedSpace.exp (t • Aᵀ)) *ᵥ u))
      (u ⬝ᵥ ((NormedSpace.exp (t • A) * (A * S0 + S0 * Aᵀ) * NormedSpace.exp (t • Aᵀ)) *ᵥ u)) t :=
    fun t => by
      simp only [hquad]
      exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
        ((ou_hasDerivAt_sandwich A S0 i j t).mul_const (u j)).const_mul (u i)
  refine strictAnti_of_deriv_neg fun t => ?_
  rw [(hd t).deriv, hLyap]
  have hET : NormedSpace.exp (t • A) = (NormedSpace.exp (t • Aᵀ))ᵀ := by
    rw [← exp_transpose, transpose_smul, transpose_transpose]
  set w := NormedSpace.exp (t • Aᵀ) *ᵥ u with hw
  have hw0 : w ≠ 0 := fun h => hu
    (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp (t • Aᵀ)) (by rw [← hw, h, mulVec_zero]))
  have hpos : 0 < w ⬝ᵥ (D *ᵥ w) := by simpa using hD.dotProduct_mulVec_pos hw0
  have hval : u ⬝ᵥ ((NormedSpace.exp (t • A) * (-(2 : ℝ) • D) * NormedSpace.exp (t • Aᵀ)) *ᵥ u) =
      -2 * (w ⬝ᵥ (D *ᵥ w)) := by
    rw [hET, ← mulVec_mulVec, ← mulVec_mulVec, ← hw, dotProduct_mulVec, vecMul_transpose, ← hw,
      smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hval]
  linarith

/-- Proposition 1(b): the pair covariance of the stationary OU process is positive definite at every
lag `τ > 0`, so `𝒜_τ` is the divergence of the two Gaussian pair laws. -/
theorem prop_1b_pair_posDef_proof (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) (τ : ℝ) (hτ : 0 < τ) :
    (gammaF S0 (ouLagCov A S0 τ)).PosDef ∧
      InformationTheory.klDiv (multivariateGaussian 0 (gammaF S0 (ouLagCov A S0 τ)))
        (multivariateGaussian 0 (gammaB (gammaF S0 (ouLagCov A S0 τ)))) =
        ENNReal.ofReal (pairAsym S0 (ouLagCov A S0 τ)) := by
  have hT := ou_transpose_of_posDef hS0
  have hu := ou_isUnit_det_of_posDef hS0
  have hET : (NormedSpace.exp (τ • Aᵀ))ᵀ = NormedSpace.exp (τ • A) := by
    rw [← exp_transpose, transpose_smul, transpose_transpose]
  have hschur : S0 - (ouLagCov A S0 τ)ᵀ * S0⁻¹ * ouLagCov A S0 τ =
      S0 - NormedSpace.exp (τ • A) * S0 * NormedSpace.exp (τ • Aᵀ) := by
    rw [ouLagCov, transpose_mul, hET, hT]
    simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu]
  have hC : (S0 - (ouLagCov A S0 τ)ᵀ * S0⁻¹ * ouLagCov A S0 τ).PosDef := by
    rw [hschur]
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun u hu0 => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_mul,
        transpose_mul, hET, hT, ← exp_transpose, transpose_smul, Matrix.mul_assoc]
    · have h := scope_sandwich_strictAnti A D S0 hD hLyap hu0 hτ
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one] at h
      rw [star_trivial, sub_mulVec, dotProduct_sub]
      linarith
  have hsemi : (gammaF S0 (ouLagCov A S0 τ)).PosSemidef := by
    let _ : Invertible S0 := hS0.isUnit.invertible
    have hps := hS0.fromBlocks₁₁ (ouLagCov A S0 τ) S0
    rw [conjTranspose_eq_transpose_of_trivial] at hps
    exact hps.mpr hC.posSemidef
  have hpos : (gammaF S0 (ouLagCov A S0 τ)).PosDef := by
    let _ : Invertible S0 := hS0.isUnit.invertible
    rw [hsemi.posDef_iff_det_ne_zero, gammaF, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    exact mul_ne_zero hS0.det_pos.ne' hC.det_pos.ne'
  exact ⟨hpos, prop_1a_klDiv_proof _ _ hpos⟩

end OUPair

/-- Proposition 1(d): the copied draw. -/
theorem prop_1d_copied_draw_proof {N : Type*} (z : Fin 2 → Fin 2 → ℝ) (π : Fin 2 → Equiv.Perm N) :
    let copied : Fin 2 → N → Fin 2 → ℝ := fun neuron _ => z neuron
    let S1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1 / 2; 1 / 2, 0]
    (fun neuron trial => copied neuron (π neuron trial)) = copied ∧ pairAsym 1 S1 = 4 / 3 ∧
      ∀ neuron, pairAsym (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of fun _ _ => S1 neuron neuron) = 0 := by
  obtain ⟨-, -, hjoint, hmarginal⟩ := prop_1d_pointwise_counterexample_proof
  refine ⟨rfl, hjoint, fun neuron => ?_⟩
  have h : (Matrix.of fun _ _ => (!![0, -1 / 2; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) neuron neuron :
      Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    ext i j
    fin_cases neuron <;> simp
  rw [h]
  exact hmarginal

/-- Proposition 1(d): pooled covariance after removal of the conditional means. -/
theorem prop_1d_pooled_cov_proof {Ω T C : Type*} [MeasurableSpace Ω] [Fintype C] (μ : C → Measure Ω)
    [∀ c, IsProbabilityMeasure (μ c)] (p : C → ℝ) (X Y : Ω → T → ℝ) (hX : Measurable X)
    (hY : Measurable Y) (hind : ∀ c, IndepFun X Y (μ c)) (s t : T)
    (hXs : ∀ c, Integrable (fun ω => X ω s) (μ c)) (hYt : ∀ c, Integrable (fun ω => Y ω t) (μ c)) :
    ∑ c, p c * ∫ ω, (X ω s - ∫ ω', X ω' s ∂(μ c)) * (Y ω t - ∫ ω', Y ω' t ∂(μ c)) ∂(μ c) = 0 := by
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [prop_1d_product_cov_proof (μ c) X Y hX hY (hind c) s t (hXs c) (hYt c), mul_zero]

/-- Proposition 2(b): a symmetric VAR(1) matrix has `Q = 0` at every lag. -/
theorem prop_2b_symmetric_var_all_lags_proof {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (k : ℕ) : antiPart ((M ^ k)ᵀ) = 0 := by
  rw [antiPart, transpose_transpose, transpose_pow, hM, sub_self, smul_zero]

end SpikingTimeAsymmetry

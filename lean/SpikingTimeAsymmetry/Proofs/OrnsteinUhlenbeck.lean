-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Matrix.Normed

/-!
# Ornstein–Uhlenbeck drift, Frobenius form and small-lag limits

For the stationary Ornstein–Uhlenbeck process `dx = A x dt + √(2D) dW` with stationary covariance
`Σ₀ ≻ 0` solving `A Σ₀ + Σ₀ Aᵀ = −2D`:

* the drift decomposes as `A = (−D + Q) Σ₀⁻¹` with `Q = ½(A Σ₀ − Σ₀ Aᵀ)`;
* `Tr(D⁻¹ Q Σ₀⁻¹ Qᵀ) = ‖D^{-1/2} Q Σ₀^{-1/2}‖_F²` for symmetric invertible square roots;
* for every antisymmetric `B` the drift `A = (−γΣ₀ + Σ₀^{1/2} B Σ₀^{1/2}) Σ₀⁻¹` has
  `Φ = ‖B‖_F² / γ`, whatever the spectrum of `Σ₀`;
* along the lag covariance `Σ_τ = Σ₀ exp(τ Aᵀ)`, both the quadratic rotational score and the
  pair time asymmetry satisfy `𝒬_τ / τ → Φ` and `𝒜_τ / τ → Φ` as `τ → 0⁺`.

The small-lag limits only use the first-order expansion `Σ_τ = Σ₀ + τ K_τ` with
`K_τ → Σ₀ Aᵀ`. Then `Q_τ = τ antiPart(K_τ)` and `Λ_p(τ) = τ M_τ` with `M_τ → 2D`. For `𝒜_τ`, the
block inverse of `Γ_b` gives the exact identity
`𝒜 = ½ Tr(C⁻¹ (2 X Σ₀⁻¹ Xᵀ − Xᵀ Σ₀⁻¹ Xᵀ − X Σ₀⁻¹ X))` with `X = Σ_τ` and the Schur complement
`C = Σ₀ − X Σ₀⁻¹ Xᵀ = τ C_τ`, `C_τ → 2D`, while the numerator equals `τ²` times the same
expression in `K_τ`. In both cases the matrix inverse is continuous at the invertible limit `2D`.
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix Filter Topology

section OrnsteinUhlenbeck

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Elementary matrix facts -/

omit [Fintype n] [DecidableEq n] in
/-- A real positive definite matrix is symmetric. -/
theorem ou_transpose_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef) : Mᵀ = M := by
  have h := hM.isHermitian.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- A real positive definite matrix has a unit determinant. -/
theorem ou_isUnit_det_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef) : IsUnit M.det :=
  hM.det_pos.ne'.isUnit

/-- For `c ≠ 0`, `(c • M)⁻¹ = c⁻¹ • M⁻¹` for every square matrix `M`. -/
theorem ou_inv_smul {c : ℝ} (hc : c ≠ 0) (M : Matrix n n ℝ) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M.det
  · have : Invertible c := invertibleOfNonzero hc
    rw [Matrix.inv_smul (k := c) (h := hM), invOf_eq_inv]
  · have hcM : ¬ IsUnit (c • M).det := by
      rw [det_smul]
      intro h
      exact hM (isUnit_of_mul_isUnit_right h)
    rw [nonsing_inv_apply_not_isUnit _ hM, nonsing_inv_apply_not_isUnit _ hcM, smul_zero]

/-- `c • M` has a unit determinant when `c ≠ 0` and `M` does. -/
theorem ou_isUnit_det_smul {c : ℝ} (hc : c ≠ 0) {M : Matrix n n ℝ} (hM : IsUnit M.det) :
    IsUnit (c • M).det := by
  rw [det_smul]
  exact (IsUnit.pow _ (isUnit_iff_ne_zero.mpr hc)).mul hM

omit [DecidableEq n] in
/-- `Tr(N Nᵀ) = Σᵢⱼ Nᵢⱼ²`. -/
theorem ou_trace_mul_transpose_self (N : Matrix n n ℝ) :
    (N * Nᵀ).trace = ∑ i, ∑ j, N i j ^ 2 := by
  simp only [trace, diag, mul_apply, transpose_apply, sq]

/-- The entropy production rate is even in the rotational matrix. -/
theorem ou_eprOU_neg (D S0 Q : Matrix n n ℝ) : eprOU D S0 (-Q) = eprOU D S0 Q := by
  simp only [eprOU, transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]

/-! ### Proposition 1(b): drift decomposition and Frobenius form -/

/-- If `A Σ₀ + Σ₀ Aᵀ = −2D` and `Σ₀ ≻ 0`, then `A = (−D + Q) Σ₀⁻¹` with
`Q = ½(A Σ₀ − Σ₀ Aᵀ)`. -/
theorem prop_1b_drift_proof (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    A = (-D + qDrift A S0) * S0⁻¹ := by
  have hD : D = -(1 / 2 : ℝ) • (A * S0 + S0 * Aᵀ) := by
    rw [hLyap]
    module
  have h1 : -D + qDrift A S0 = A * S0 := by
    rw [hD, qDrift]
    module
  rw [h1, mul_nonsing_inv_cancel_right _ _ (ou_isUnit_det_of_posDef hS0)]

/-- `Tr(D⁻¹ Q Σ₀⁻¹ Qᵀ) = ‖R⁻¹ Q S⁻¹‖_F²` for symmetric square roots `R` of `D` and `S` of `Σ₀`.
Invertibility of `R` and `S` is not needed for this identity. -/
theorem prop_1b_frobenius_proof (D S0 Q R S : Matrix n n ℝ) (hR : Rᵀ = R) (hS : Sᵀ = S)
    (hRR : R * R = D) (hSS : S * S = S0) (_hRu : IsUnit R.det) (_hSu : IsUnit S.det) :
    eprOU D S0 Q = ∑ i, ∑ j, ((R⁻¹ * Q * S⁻¹) i j) ^ 2 := by
  have hRinvT : R⁻¹ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hR]
  have hSinvT : S⁻¹ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hS]
  have key : eprOU D S0 Q = (R⁻¹ * Q * S⁻¹ * (R⁻¹ * Q * S⁻¹)ᵀ).trace := by
    rw [eprOU, ← hRR, ← hSS, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [transpose_mul, hRinvT, hSinvT, Matrix.mul_assoc]
    conv_lhs => rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [key, ou_trace_mul_transpose_self]

/-! ### Proposition 3(b): no universal dissipation law -/

/-- For antisymmetric `B`, `γ > 0`, `Σ₀ = S S`, `D = γ Σ₀` and `Q = S B S`, the drift
`A = (−D + Q) Σ₀⁻¹` solves the stationary Lyapunov equation, has rotational matrix `Q`, and
`Φ = ‖B‖_F² / γ`. -/
theorem prop_3b_no_universal_law_proof {n : Type*} [Fintype n] [DecidableEq n]
    (B S : Matrix n n ℝ) (γ : ℝ) (hB : Bᵀ = -B) (hγ : 0 < γ) (hS : Sᵀ = S)
    (hSu : IsUnit S.det) :
    let S0 := S * S
    let Q := S * B * S
    let D := γ • S0
    let A := (-D + Q) * S0⁻¹
    A * S0 + S0 * Aᵀ = -(2 : ℝ) • D ∧ qDrift A S0 = Q ∧
      eprOU D S0 Q = (∑ i, ∑ j, B i j ^ 2) / γ := by
  intro S0 Q D A
  have hS0u : IsUnit S0.det := by
    simp only [S0, det_mul]
    exact hSu.mul hSu
  have hS0T : S0ᵀ = S0 := by simp only [S0, transpose_mul, hS]
  have hQT : Qᵀ = -Q := by
    simp only [Q, transpose_mul, hS, hB, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hDT : Dᵀ = D := by simp only [D, transpose_smul, hS0T]
  have hS0invT : S0⁻¹ᵀ = S0⁻¹ := by rw [transpose_nonsing_inv, hS0T]
  have hAS0 : A * S0 = -D + Q := nonsing_inv_mul_cancel_right _ _ hS0u
  have hAT : Aᵀ = S0⁻¹ * (-D + -Q) := by
    simp only [A, transpose_mul, hS0invT, transpose_add, transpose_neg, hDT, hQT]
  have hS0AT : S0 * Aᵀ = -D + -Q := by rw [hAT, mul_nonsing_inv_cancel_left _ _ hS0u]
  refine ⟨?_, ?_, ?_⟩
  · rw [hAS0, hS0AT]
    module
  · rw [qDrift, hAS0, hS0AT]
    module
  · have hprod : D⁻¹ * Q * S0⁻¹ * Qᵀ = γ⁻¹ • (S⁻¹ * (B * Bᵀ) * S) := by
      simp only [D, ou_inv_smul hγ.ne' S0, S0, Q, Matrix.mul_inv_rev, transpose_mul, hS,
        Matrix.smul_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hSu,
        mul_nonsing_inv_cancel_left _ _ hSu]
    rw [eprOU, hprod, trace_smul, Matrix.mul_assoc, trace_mul_comm,
      mul_nonsing_inv_cancel_right _ _ hSu, ou_trace_mul_transpose_self, smul_eq_mul,
      div_eq_inv_mul]

/-! ### Proposition 1(b): small-lag limit of the quadratic rotational score -/

/-- `Λ_p` along `Σ_τ = Σ₀ + τ K` for symmetric invertible `Σ₀`. -/
theorem ou_lambdaP_expand (S0 K : Matrix n n ℝ) (τ : ℝ) (hT : S0ᵀ = S0) (hu : IsUnit S0.det) :
    lambdaP S0 (S0 + τ • K) =
      τ • (-(K + Kᵀ) - (τ / 2) • (Kᵀ * S0⁻¹ * K + K * S0⁻¹ * Kᵀ)) := by
  simp only [lambdaP, transpose_add, transpose_smul, hT, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, mul_nonsing_inv _ hu,
    nonsing_inv_mul _ hu, Matrix.mul_one, Matrix.one_mul]
  module

omit [Fintype n] [DecidableEq n] in
/-- `Q_τ` along `Σ_τ = Σ₀ + τ K` for symmetric `Σ₀`. -/
theorem ou_antiPart_expand (S0 K : Matrix n n ℝ) (τ : ℝ) (hT : S0ᵀ = S0) :
    antiPart (S0 + τ • K) = τ • antiPart K := by
  simp only [antiPart, transpose_add, transpose_smul, hT]
  module

/-- `𝒬_τ / τ` along `Σ_τ = Σ₀ + τ K`, `τ ≠ 0`, in terms of the rescaled `Λ_p / τ`. -/
theorem ou_rotScore_div (S0 K : Matrix n n ℝ) {τ : ℝ} (hτ : τ ≠ 0) (hT : S0ᵀ = S0)
    (hu : IsUnit S0.det) :
    rotScore S0 (S0 + τ • K) / τ =
      2 * ((-(K + Kᵀ) - (τ / 2) • (Kᵀ * S0⁻¹ * K + K * S0⁻¹ * Kᵀ))⁻¹ * antiPart K * S0⁻¹ *
        (antiPart K)ᵀ).trace := by
  rw [rotScore, ou_lambdaP_expand S0 K τ hT hu, ou_antiPart_expand S0 K τ hT, ou_inv_smul hτ,
    transpose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  field_simp

omit [Fintype n] [DecidableEq n] in
/-- Transposition preserves limits. -/
theorem ou_tendsto_transpose {α : Type*} {l : Filter α} {f : α → Matrix n n ℝ}
    {X : Matrix n n ℝ} (h : Tendsto f l (𝓝 X)) : Tendsto (fun a => (f a)ᵀ) l (𝓝 Xᵀ) :=
  ((continuous_id.matrix_transpose).tendsto X).comp h

omit [DecidableEq n] in
/-- The trace preserves limits. -/
theorem ou_tendsto_trace {α : Type*} {l : Filter α} {f : α → Matrix n n ℝ}
    {X : Matrix n n ℝ} (h : Tendsto f l (𝓝 X)) : Tendsto (fun a => (f a).trace) l (𝓝 X.trace) :=
  ((continuous_id.matrix_trace).tendsto X).comp h

/-- The matrix inverse preserves limits at an invertible limit. -/
theorem ou_tendsto_inv {α : Type*} {l : Filter α} {f : α → Matrix n n ℝ}
    {X : Matrix n n ℝ} (hX : IsUnit X.det) (h : Tendsto f l (𝓝 X)) :
    Tendsto (fun a => (f a)⁻¹) l (𝓝 X⁻¹) := by
  have hc : ContinuousAt Ring.inverse X.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hX.ne_zero
  exact (continuousAt_matrix_inv X hc).tendsto.comp h

omit [Fintype n] [DecidableEq n] in
/-- `antiPart` preserves limits. -/
theorem ou_tendsto_antiPart {α : Type*} {l : Filter α} {f : α → Matrix n n ℝ}
    {X : Matrix n n ℝ} (h : Tendsto f l (𝓝 X)) :
    Tendsto (fun a => antiPart (f a)) l (𝓝 (antiPart X)) :=
  (h.sub (ou_tendsto_transpose h)).const_smul (1 / 2 : ℝ)

/-- Rescaled `Λ_p / τ` converges to `−(L + Lᵀ)` when `K_τ → L`. -/
theorem ou_tendsto_lambdaScaled (S0 L : Matrix n n ℝ) (K : ℝ → Matrix n n ℝ)
    (hK : Tendsto K (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun τ => -(K τ + (K τ)ᵀ) - (τ / 2) • ((K τ)ᵀ * S0⁻¹ * K τ + K τ * S0⁻¹ * (K τ)ᵀ))
      (𝓝[>] 0) (𝓝 (-(L + Lᵀ))) := by
  have hτ : Tendsto (fun τ : ℝ => τ / 2) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h0.div_const 2
  have hKT := ou_tendsto_transpose hK
  have hquad : Tendsto (fun τ => (K τ)ᵀ * S0⁻¹ * K τ + K τ * S0⁻¹ * (K τ)ᵀ) (𝓝[>] 0)
      (𝓝 (Lᵀ * S0⁻¹ * L + L * S0⁻¹ * Lᵀ)) :=
    ((hKT.mul tendsto_const_nhds).mul hK).add ((hK.mul tendsto_const_nhds).mul hKT)
  simpa using (hK.add hKT).neg.sub (hτ.smul hquad)

/-- Small-lag limit of `𝒬_τ / τ` for any lag covariance with first-order expansion
`Σ_τ = Σ₀ + τ K_τ`, `K_τ → L`, whose symmetric part satisfies `−(L + Lᵀ) = 2D`. -/
theorem ou_tendsto_rotScore (S0 L D : Matrix n n ℝ) (St : ℝ → Matrix n n ℝ) (hT : S0ᵀ = S0)
    (hu : IsUnit S0.det) (hDu : IsUnit D.det)
    (hK : Tendsto (fun τ => τ⁻¹ • (St τ - S0)) (𝓝[>] 0) (𝓝 L))
    (hLD : -(L + Lᵀ) = (2 : ℝ) • D) :
    Tendsto (fun τ => rotScore S0 (St τ) / τ) (𝓝[>] 0) (𝓝 (eprOU D S0 (antiPart L))) := by
  set K : ℝ → Matrix n n ℝ := fun τ => τ⁻¹ • (St τ - S0) with hKdef
  have hTwoD : IsUnit ((2 : ℝ) • D).det := ou_isUnit_det_smul two_ne_zero hDu
  have hM := ou_tendsto_lambdaScaled S0 L K hK
  rw [hLD] at hM
  have hA := ou_tendsto_antiPart hK
  have hlim := (ou_tendsto_trace ((((ou_tendsto_inv hTwoD hM).mul hA).mul
    (tendsto_const_nhds (x := S0⁻¹))).mul (ou_tendsto_transpose hA))).const_mul 2
  have hval : 2 * (((2 : ℝ) • D)⁻¹ * antiPart L * S0⁻¹ * (antiPart L)ᵀ).trace =
      eprOU D S0 (antiPart L) := by
    rw [ou_inv_smul two_ne_zero, eprOU]
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul]
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have hSt : St τ = S0 + τ • K τ := by
    simp only [K, smul_smul, mul_inv_cancel₀ hτ0, one_smul]
    abel
  rw [hSt, ou_rotScore_div S0 (K τ) hτ0 hT hu]

/-- `τ⁻¹ (exp(τ B) − 1) → B` as `τ → 0`, `τ ≠ 0`. -/
theorem ou_exp_slope (B : Matrix n n ℝ) :
    Tendsto (fun τ : ℝ => τ⁻¹ • (NormedSpace.exp (τ • B) - 1)) (𝓝[≠] 0) (𝓝 B) := by
  open scoped Matrix.Norms.Operator in
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) B (0 : ℝ)
  rw [hasDerivAt_iff_tendsto_slope] at h
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] at h
  refine h.congr ?_
  intro τ
  simp only [slope_def_module, sub_zero, zero_smul, NormedSpace.exp_zero]
  rfl

/-- `τ⁻¹ (Σ₀ exp(τ Aᵀ) − Σ₀) → Σ₀ Aᵀ` as `τ → 0⁺`. -/
theorem ou_lagCov_slope (A S0 : Matrix n n ℝ) :
    Tendsto (fun τ : ℝ => τ⁻¹ • (ouLagCov A S0 τ - S0)) (𝓝[>] 0) (𝓝 (S0 * Aᵀ)) := by
  have h := tendsto_nhdsWithin_mono_left (fun x (hx : 0 < x) => hx.ne') (ou_exp_slope Aᵀ)
  have h' := (tendsto_const_nhds (x := S0)).mul h
  refine h'.congr ?_
  intro τ
  simp only [ouLagCov, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one]

/-- For the stationary OU process, `𝒬_τ / τ → Tr(D⁻¹ Q Σ₀⁻¹ Qᵀ)` as `τ → 0⁺`. -/
theorem prop_1b_limit_rotScore_proof (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    Tendsto (fun τ : ℝ => rotScore S0 (ouLagCov A S0 τ) / τ) (𝓝[>] 0)
      (𝓝 (eprOU D S0 (qDrift A S0))) := by
  have hT := ou_transpose_of_posDef hS0
  have hL : -(S0 * Aᵀ + (S0 * Aᵀ)ᵀ) = (2 : ℝ) • D := by
    rw [transpose_mul, transpose_transpose, hT, add_comm, hLyap, neg_smul, neg_neg]
  have hQ : antiPart (S0 * Aᵀ) = -qDrift A S0 := by
    rw [antiPart, qDrift, transpose_mul, transpose_transpose, hT]
    module
  have h := ou_tendsto_rotScore S0 (S0 * Aᵀ) D (ouLagCov A S0) hT (ou_isUnit_det_of_posDef hS0)
    (ou_isUnit_det_of_posDef hD) (ou_lagCov_slope A S0) hL
  rwa [hQ, ou_eprOU_neg] at h

/-! ### Proposition 1(b): small-lag limit of the pair time asymmetry -/

omit [DecidableEq n] in
/-- The trace of a square block matrix is the sum of the traces of its diagonal blocks. -/
theorem ou_trace_fromBlocks (A B C D : Matrix n n ℝ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [trace, Fintype.sum_sum_type]

/-- The time-reversed pair covariance is `[[Σ₀, Xᵀ], [X, Σ₀]]`. -/
theorem ou_gammaB_gammaF (S X : Matrix n n ℝ) : gammaB (gammaF S X) = fromBlocks S Xᵀ X S := by
  simp [gammaB, gammaF, swapP, fromBlocks_multiply]

/-- Block-inverse form of the pair time asymmetry: if `Σ₀` and the Schur complement
`C = Σ₀ − X Σ₀⁻¹ Xᵀ` of `Γ_b` are invertible, then
`𝒜 = ½ Tr(C⁻¹ (2 X Σ₀⁻¹ Xᵀ − Xᵀ Σ₀⁻¹ Xᵀ − X Σ₀⁻¹ X))`. -/
theorem ou_pairAsym_schur (S X : Matrix n n ℝ) (hu : IsUnit S.det)
    (hCu : IsUnit (S - X * S⁻¹ * Xᵀ).det) :
    pairAsym S X = (1 / 2 : ℝ) * ((S - X * S⁻¹ * Xᵀ)⁻¹ *
      ((2 : ℝ) • (X * S⁻¹ * Xᵀ) - Xᵀ * S⁻¹ * Xᵀ - X * S⁻¹ * X)).trace := by
  let _ : Invertible S := invertibleOfIsUnitDet S hu
  have hCu' : IsUnit (S - X * ⅟S * Xᵀ).det := by rwa [invOf_eq_nonsing_inv]
  let _ : Invertible (S - X * ⅟S * Xᵀ) := invertibleOfIsUnitDet _ hCu'
  let _ : Invertible (fromBlocks S Xᵀ X S) := fromBlocks₁₁Invertible S Xᵀ X S
  have hinv := invOf_fromBlocks₁₁_eq S Xᵀ X S
  simp only [invOf_eq_nonsing_inv] at hinv
  set Ci := (S - X * S⁻¹ * Xᵀ)⁻¹ with hCi
  have hCiC : Ci * (S - X * S⁻¹ * Xᵀ) = 1 := nonsing_inv_mul _ hCu
  have f1 := trace_mul_comm (S⁻¹ * Xᵀ) (Ci * X)
  have f2 := trace_mul_comm (S⁻¹ * Xᵀ) (Ci * Xᵀ)
  have f3 : (Ci * S).trace = (1 : Matrix n n ℝ).trace + (Ci * (X * S⁻¹ * Xᵀ)).trace := by
    have h : Ci * S = 1 + Ci * (X * S⁻¹ * Xᵀ) := by
      rw [← hCiC, ← Matrix.mul_add, sub_add_cancel]
    rw [h, trace_add]
  simp only [Matrix.mul_assoc] at f1 f2 f3
  rw [pairAsym, ou_gammaB_gammaF, hinv, gammaF, fromBlocks_multiply, ← fromBlocks_one,
    trace_sub, ou_trace_fromBlocks, ou_trace_fromBlocks]
  simp only [trace_add, trace_sub, trace_neg, trace_smul, smul_eq_mul, Matrix.add_mul,
    Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_assoc, nonsing_inv_mul _ hu,
    Matrix.mul_one]
  linarith [f1, f2, f3]

/-- The Schur complement `Σ₀ − X Σ₀⁻¹ Xᵀ` along `X = Σ₀ + τ K`. -/
theorem ou_schur_expand (S K : Matrix n n ℝ) (τ : ℝ) (hT : Sᵀ = S) (hu : IsUnit S.det) :
    S - (S + τ • K) * S⁻¹ * (S + τ • K)ᵀ = τ • (-(K + Kᵀ) - τ • (K * S⁻¹ * Kᵀ)) := by
  simp only [transpose_add, transpose_smul, hT, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, mul_nonsing_inv _ hu,
    nonsing_inv_mul _ hu, Matrix.mul_one, Matrix.one_mul]
  module

/-- The quadratic numerator `2 X Σ₀⁻¹ Xᵀ − Xᵀ Σ₀⁻¹ Xᵀ − X Σ₀⁻¹ X` along `X = Σ₀ + τ K` is
`τ²` times the same expression in `K`. -/
theorem ou_numer_expand (S K : Matrix n n ℝ) (τ : ℝ) (hT : Sᵀ = S) (hu : IsUnit S.det) :
    (2 : ℝ) • ((S + τ • K) * S⁻¹ * (S + τ • K)ᵀ) - (S + τ • K)ᵀ * S⁻¹ * (S + τ • K)ᵀ -
        (S + τ • K) * S⁻¹ * (S + τ • K) =
      (τ * τ) • ((2 : ℝ) • (K * S⁻¹ * Kᵀ) - Kᵀ * S⁻¹ * Kᵀ - K * S⁻¹ * K) := by
  simp only [transpose_add, transpose_smul, hT, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, mul_nonsing_inv _ hu,
    nonsing_inv_mul _ hu, Matrix.mul_one, Matrix.one_mul]
  module

/-- `𝒜_τ / τ` along `Σ_τ = Σ₀ + τ K`, `τ ≠ 0`, in terms of the rescaled Schur complement. -/
theorem ou_pairAsym_div (S K : Matrix n n ℝ) {τ : ℝ} (hτ : τ ≠ 0) (hT : Sᵀ = S)
    (hu : IsUnit S.det) (hM : IsUnit (-(K + Kᵀ) - τ • (K * S⁻¹ * Kᵀ)).det) :
    pairAsym S (S + τ • K) / τ =
      (1 / 2 : ℝ) * ((-(K + Kᵀ) - τ • (K * S⁻¹ * Kᵀ))⁻¹ *
        ((2 : ℝ) • (K * S⁻¹ * Kᵀ) - Kᵀ * S⁻¹ * Kᵀ - K * S⁻¹ * K)).trace := by
  have hC : IsUnit (S - (S + τ • K) * S⁻¹ * (S + τ • K)ᵀ).det := by
    rw [ou_schur_expand S K τ hT hu]
    exact ou_isUnit_det_smul hτ hM
  rw [ou_pairAsym_schur S (S + τ • K) hu hC, ou_schur_expand S K τ hT hu,
    ou_numer_expand S K τ hT hu, ou_inv_smul hτ]
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  field_simp

/-- Small-lag limit of `𝒜_τ / τ` for any lag covariance with first-order expansion
`Σ_τ = Σ₀ + τ K_τ`, `K_τ → L`, whose symmetric part satisfies `−(L + Lᵀ) = 2D`. -/
theorem ou_tendsto_pairAsym (S0 L D : Matrix n n ℝ) (St : ℝ → Matrix n n ℝ) (hT : S0ᵀ = S0)
    (hu : IsUnit S0.det) (hDu : IsUnit D.det)
    (hK : Tendsto (fun τ => τ⁻¹ • (St τ - S0)) (𝓝[>] 0) (𝓝 L))
    (hLD : -(L + Lᵀ) = (2 : ℝ) • D) :
    Tendsto (fun τ => pairAsym S0 (St τ) / τ) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * (((2 : ℝ) • D)⁻¹ *
        ((2 : ℝ) • (L * S0⁻¹ * Lᵀ) - Lᵀ * S0⁻¹ * Lᵀ - L * S0⁻¹ * L)).trace)) := by
  set K : ℝ → Matrix n n ℝ := fun τ => τ⁻¹ • (St τ - S0) with hKdef
  have hTwoD : IsUnit ((2 : ℝ) • D).det := ou_isUnit_det_smul two_ne_zero hDu
  have hτ : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hKT := ou_tendsto_transpose hK
  have hM : Tendsto (fun τ => -(K τ + (K τ)ᵀ) - τ • (K τ * S0⁻¹ * (K τ)ᵀ)) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) • D)) := by
    rw [← hLD]
    simpa using (hK.add hKT).neg.sub (hτ.smul ((hK.mul tendsto_const_nhds).mul hKT))
  have hW : Tendsto (fun τ => (2 : ℝ) • (K τ * S0⁻¹ * (K τ)ᵀ) - (K τ)ᵀ * S0⁻¹ * (K τ)ᵀ -
      K τ * S0⁻¹ * K τ) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) • (L * S0⁻¹ * Lᵀ) - Lᵀ * S0⁻¹ * Lᵀ - L * S0⁻¹ * L)) :=
    ((((hK.mul tendsto_const_nhds).mul hKT).const_smul (2 : ℝ)).sub
      ((hKT.mul tendsto_const_nhds).mul hKT)).sub ((hK.mul tendsto_const_nhds).mul hK)
  have hlim := (ou_tendsto_trace ((ou_tendsto_inv hTwoD hM).mul hW)).const_mul (1 / 2 : ℝ)
  have hdet : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      IsUnit (-(K τ + (K τ)ᵀ) - τ • (K τ * S0⁻¹ * (K τ)ᵀ)).det := by
    have hd := ((continuous_id.matrix_det.tendsto _).comp hM).eventually_ne hTwoD.ne_zero
    filter_upwards [hd] with τ hτ'
    exact isUnit_iff_ne_zero.mpr hτ'
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hdet] with τ hτ hdτ
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have hSt : St τ = S0 + τ • K τ := by
    simp only [K, smul_smul, mul_inv_cancel₀ hτ0, one_smul]
    abel
  rw [hSt, ou_pairAsym_div S0 (K τ) hτ0 hT hu hdτ]

/-- Value of the small-lag limit when `L = −D − V` with `D` symmetric invertible and `V`
antisymmetric: it is `Tr(D⁻¹ V Σ₀⁻¹ Vᵀ)`. -/
theorem ou_pairAsym_limit_value (S D V : Matrix n n ℝ) (hDu : IsUnit D.det) (hDT : Dᵀ = D)
    (hVT : Vᵀ = -V) :
    (1 / 2 : ℝ) * (((2 : ℝ) • D)⁻¹ * ((2 : ℝ) • ((-D - V) * S⁻¹ * (-D - V)ᵀ) -
      (-D - V)ᵀ * S⁻¹ * (-D - V)ᵀ - (-D - V) * S⁻¹ * (-D - V))).trace = eprOU D S V := by
  have g2 : (D⁻¹ * (V * (S⁻¹ * D))).trace = (S⁻¹ * V).trace := by
    rw [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hDu,
      Matrix.mul_one, trace_mul_comm]
  rw [ou_inv_smul two_ne_zero, eprOU]
  simp only [transpose_sub, transpose_neg, hDT, hVT, sub_neg_eq_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hDu,
    trace_add, trace_sub, trace_neg, trace_smul, smul_eq_mul]
  linarith [g2]

/-- For the stationary OU process, `𝒜_τ / τ → Tr(D⁻¹ Q Σ₀⁻¹ Qᵀ)` as `τ → 0⁺`. -/
theorem prop_1b_limit_pairAsym_proof (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    Tendsto (fun τ : ℝ => pairAsym S0 (ouLagCov A S0 τ) / τ) (𝓝[>] 0)
      (𝓝 (eprOU D S0 (qDrift A S0))) := by
  have hT := ou_transpose_of_posDef hS0
  have hL : -(S0 * Aᵀ + (S0 * Aᵀ)ᵀ) = (2 : ℝ) • D := by
    rw [transpose_mul, transpose_transpose, hT, add_comm, hLyap, neg_smul, neg_neg]
  have hLV : S0 * Aᵀ = -D - qDrift A S0 := by
    have hD' : D = -(1 / 2 : ℝ) • (A * S0 + S0 * Aᵀ) := by
      rw [hLyap]
      module
    rw [hD', qDrift]
    module
  have hVT : (qDrift A S0)ᵀ = -qDrift A S0 := by
    rw [qDrift, transpose_smul, transpose_sub, transpose_mul, transpose_mul, transpose_transpose,
      hT]
    module
  have h := ou_tendsto_pairAsym S0 (S0 * Aᵀ) D (ouLagCov A S0) hT (ou_isUnit_det_of_posDef hS0)
    (ou_isUnit_det_of_posDef hD) (ou_lagCov_slope A S0) hL
  rwa [hLV, ou_pairAsym_limit_value S0 D (qDrift A S0) (ou_isUnit_det_of_posDef hD)
    (ou_transpose_of_posDef hD) hVT] at h

end OrnsteinUhlenbeck

end SpikingTimeAsymmetry

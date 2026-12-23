-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Defs
public import SpikingTimeAsymmetry.Proofs.HalfLineFourier
public import SpikingTimeAsymmetry.Proofs.OUDecay
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cross-spectral density: reversal symmetry and the Ornstein–Uhlenbeck sum rule

* For a second-order stationary process `R(-τ) = R(τ)ᵀ`, so `S(ω)` is Hermitian.
* `S(ω)ᵢⱼ - S(ω)ⱼᵢ = 2i Im S(ω)ᵢⱼ` is the Fourier transform of `R(τ)ᵢⱼ - R(-τ)ᵢⱼ`. If `Im S` vanishes
  and `R` is continuous and integrable, Fourier inversion gives `R(τ) = R(-τ)` for every `τ`.
* For the stationary Ornstein–Uhlenbeck process,
  `Im S(ω)ᵢⱼ = -2 ∫₀^∞ hᵢⱼ(t) sin(ωt) dt` with `h(t) = ½ (exp(tA) S0 - S0 exp(tAᵀ))`, `h(0) = 0` and
  `h'(0) = Q`. The sine-transform sum rule then gives `Q = -(1/π) ∫₀^∞ ω Im S(ω) dω`.
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix MeasureTheory Filter Topology FourierTransform Set

section Reversal

variable {n : Type*} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → n → ℝ}

/-- `E[x_s x_tᵀ] = E[x_t x_sᵀ]ᵀ`. -/
theorem secondMoment_transpose (t s : ℝ) : (secondMoment μ X t s)ᵀ = secondMoment μ X s t := by
  ext i j
  simp only [secondMoment, transpose_apply, Matrix.of_apply]
  exact integral_congr_ae (Eventually.of_forall fun w => mul_comm _ _)

/-- `E[x_t x_{t-τ}ᵀ] = R(τ)` for every `t`. -/
theorem secondMoment_eq_autocov (hX : IsSecondOrderStationary μ X) (t τ : ℝ) :
    secondMoment μ X t (t - τ) = autocov μ X τ := by
  have h := hX.shift 0 (-τ) t
  rw [zero_add, neg_add_eq_sub] at h
  exact h

/-- `R(-τ) = R(τ)ᵀ`. -/
theorem autocov_neg (hX : IsSecondOrderStationary μ X) (τ : ℝ) :
    autocov μ X (-τ) = (autocov μ X τ)ᵀ := by
  have h := hX.shift (-τ) 0 τ
  rw [neg_add_cancel, zero_add] at h
  rw [autocov, neg_neg, h, autocov, secondMoment_transpose]

/-- Reversal symmetry of the second moments means `R(-τ) = R(τ)` for every `τ`. -/
theorem reversible_iff_autocov (hX : IsSecondOrderStationary μ X) :
    IsSecondOrderReversible μ X ↔ ∀ τ, autocov μ X (-τ) = autocov μ X τ := by
  constructor
  · intro h τ
    have h1 := h 0 (-τ)
    rw [neg_zero] at h1
    exact h1
  · intro h t s
    have h1 := secondMoment_eq_autocov hX (-t) (s - t)
    have h2 := secondMoment_eq_autocov hX t (t - s)
    have e1 : -t - (s - t) = -s := by ring
    have e2 : t - (t - s) = s := by ring
    rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2, ← h (t - s), neg_sub]

end Reversal

section Spectrum

variable {n : Type*} {R : ℝ → Matrix n n ℝ}

private theorem cexp_conj (w τ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (-(Complex.I * w * ((-τ : ℝ) : ℂ)))) =
      Complex.exp (-(Complex.I * w * τ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

/-- Multiplication by `e^{-iωτ}` keeps a real function integrable. -/
theorem integrable_mul_cexp {f : ℝ → ℝ} (hf : Integrable f) (w : ℝ) :
    Integrable fun τ : ℝ => (f τ : ℂ) * Complex.exp (-(Complex.I * w * τ)) := by
  refine hf.ofReal.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun τ => ?_)
  rw [Complex.norm_exp]
  simp

/-- `S(ω)` is Hermitian whenever `R(-τ) = R(τ)ᵀ`. -/
theorem crossSpectrum_isHermitian_of_neg (hR : ∀ τ, R (-τ) = (R τ)ᵀ) (w : ℝ) :
    (crossSpectrum R w).IsHermitian := by
  ext i j
  rw [conjTranspose_apply, Complex.star_def]
  simp only [crossSpectrum, Matrix.of_apply]
  rw [← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  simp only [map_mul, Complex.conj_ofReal, cexp_conj, hR, transpose_apply]

/-- The Fourier transform of `R(τ)ᵢⱼ - R(-τ)ᵢⱼ` is `2i Im S(2πξ)ᵢⱼ`. -/
theorem fourier_odd_part (hR : ∀ τ, R (-τ) = (R τ)ᵀ) (hint : ∀ i j, Integrable fun τ => R τ i j)
    (i j : n) (ξ : ℝ) :
    𝓕 (fun τ : ℝ => ((R τ i j - R (-τ) i j : ℝ) : ℂ)) ξ =
      2 * Complex.I * ((crossSpectrum R (2 * Real.pi * ξ) i j).im : ℂ) := by
  have hexp : ∀ k l : n, Integrable fun τ : ℝ =>
      (R τ k l : ℂ) * Complex.exp (-(Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * τ)) := fun k l =>
    integrable_mul_cexp (hint k l) _
  have h1 : 𝓕 (fun τ : ℝ => ((R τ i j - R (-τ) i j : ℝ) : ℂ)) ξ =
      crossSpectrum R (2 * Real.pi * ξ) i j - crossSpectrum R (2 * Real.pi * ξ) j i := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [crossSpectrum, Matrix.of_apply]
    rw [← integral_sub (hexp i j) (hexp j i)]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [hR, transpose_apply, smul_eq_mul]
    have harg : ((-2 * Real.pi * τ * ξ : ℝ) : ℂ) * Complex.I =
        -(Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * τ) := by push_cast; ring
    rw [harg]
    push_cast
    ring
  have h2 : crossSpectrum R (2 * Real.pi * ξ) j i =
      (starRingEnd ℂ) (crossSpectrum R (2 * Real.pi * ξ) i j) :=
    ((crossSpectrum_isHermitian_of_neg hR (2 * Real.pi * ξ)).apply j i).symm
  rw [h1, h2, Complex.sub_conj]
  push_cast
  ring

/-- For continuous integrable `R` with `R(-τ) = R(τ)ᵀ`: `R(-τ) = R(τ)` for all `τ` if and only if
`Im S(ω) = 0` for all `ω`. -/
theorem symm_iff_imPart_eq_zero (hR : ∀ τ, R (-τ) = (R τ)ᵀ)
    (hint : ∀ i j, Integrable fun τ => R τ i j) (hcont : ∀ i j, Continuous fun τ => R τ i j) :
    (∀ τ, R (-τ) = R τ) ↔ ∀ w, imPart (crossSpectrum R w) = 0 := by
  constructor
  · intro h w
    ext i j
    have hsymm : crossSpectrum R w j i = crossSpectrum R w i j := by
      simp only [crossSpectrum, Matrix.of_apply]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      have : R τ j i = R τ i j := by
        rw [← transpose_apply (R τ), ← hR, h]
      simp only [this]
    have hherm := (crossSpectrum_isHermitian_of_neg hR w).apply i j
    rw [hsymm, Complex.star_def] at hherm
    have him := Complex.conj_eq_iff_im.mp hherm
    simpa [imPart] using him
  · intro h τ
    ext i j
    set f : ℝ → ℂ := fun τ => ((R τ i j - R (-τ) i j : ℝ) : ℂ) with hf
    have hF : 𝓕 f = 0 := by
      funext ξ
      have h0 : (crossSpectrum R (2 * Real.pi * ξ) i j).im = 0 := by
        have := congrFun (congrFun (h (2 * Real.pi * ξ)) i) j
        simpa [imPart] using this
      rw [hf, fourier_odd_part hR hint i j ξ, h0]
      simp
    have hfc : Continuous f :=
      Complex.continuous_ofReal.comp ((hcont i j).sub ((hcont i j).comp continuous_neg))
    have hfi : Integrable f := ((hint i j).sub ((hint i j).comp_neg)).ofReal
    have hinv := hfc.fourierInv_fourier_eq hfi (by rw [hF]; exact integrable_zero _ _ _)
    have hzero : f τ = 0 := by
      rw [← hinv, hF, Real.fourierInv_eq]
      simp
    have hreal : R τ i j - R (-τ) i j = 0 := Complex.ofReal_eq_zero.mp hzero
    linarith

end Spectrum

section ReversalStatements

variable {n : Type*} {Ω : Type*} [MeasurableSpace Ω]

/-- Proposition 3(c): the integrals for `S(ω)` converge absolutely and `S(ω) = S(ω)†`. -/
theorem prop_3c_hermitian_proof (μ : Measure Ω) (X : ℝ → Ω → n → ℝ)
    (hX : IsSecondOrderStationary μ X) (hint : ∀ i j, Integrable fun τ => autocov μ X τ i j) (w : ℝ) :
    (∀ i j, Integrable fun τ : ℝ =>
      (autocov μ X τ i j : ℂ) * Complex.exp (-(Complex.I * w * τ))) ∧
      (crossSpectrum (autocov μ X) w).IsHermitian :=
  ⟨fun i j => integrable_mul_cexp (hint i j) w,
    crossSpectrum_isHermitian_of_neg (autocov_neg hX) w⟩

/-- Proposition 3(c): reversal symmetry if and only if `Im S(ω) = 0` for all `ω`. -/
theorem prop_3c_reversal_iff_proof (μ : Measure Ω) (X : ℝ → Ω → n → ℝ)
    (hX : IsSecondOrderStationary μ X) (hint : ∀ i j, Integrable fun τ => autocov μ X τ i j)
    (hcont : ∀ i j, Continuous fun τ => autocov μ X τ i j) :
    IsSecondOrderReversible μ X ↔ ∀ w, imPart (crossSpectrum (autocov μ X) w) = 0 :=
  (reversible_iff_autocov hX).trans (symm_iff_imPart_eq_zero (autocov_neg hX) hint hcont)

end ReversalStatements

section OUSumRule

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `R(τ) = exp(τA) S0` for `τ ≥ 0`. -/
theorem ouAutocov_of_nonneg (A S0 : Matrix n n ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ouAutocov A S0 τ = NormedSpace.exp (τ • A) * S0 := by
  rw [ouAutocov, ite_eq_left hτ]

/-- `R(-τ) = R(τ)ᵀ` for the Ornstein–Uhlenbeck autocovariance. -/
theorem ouAutocov_neg {A S0 : Matrix n n ℝ} (hT : S0ᵀ = S0) (τ : ℝ) :
    ouAutocov A S0 (-τ) = (ouAutocov A S0 τ)ᵀ := by
  have hE : ∀ t : ℝ, (NormedSpace.exp (t • A))ᵀ = NormedSpace.exp (t • Aᵀ) := fun t => by
    rw [← transpose_smul, exp_transpose]
  have hE' : ∀ t : ℝ, (NormedSpace.exp (t • Aᵀ))ᵀ = NormedSpace.exp (t • A) := fun t => by
    rw [← hE, transpose_transpose]
  rcases lt_trichotomy τ 0 with h | h | h
  · rw [ouAutocov_of_nonneg A S0 (by linarith : 0 ≤ -τ), ouAutocov, ite_eq_right (not_le.mpr h),
      transpose_mul, hE', hT]
  · subst h
    simp [ouAutocov, hT]
  · rw [ouAutocov, ite_eq_right (by linarith), neg_neg, ouAutocov_of_nonneg A S0 h.le, transpose_mul, hE,
      hT]

/-- Entries of `R` are bounded by `B e^{-c|τ|}`. -/
theorem ouAutocov_decay (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    ∃ B c : ℝ, 0 ≤ B ∧ 0 < c ∧ ∀ τ i j, |ouAutocov A S0 τ i j| ≤ B * Real.exp (-c * |τ|) := by
  obtain ⟨C, c, hC, hc, hA⟩ := ou_exp_decay A D S0 hS0 hD hLyap
  obtain ⟨B, hB, hb⟩ := ou_sandwich_decay hC hA 1 S0
  have hpos : ∀ τ, 0 ≤ τ → ∀ i j, |ouAutocov A S0 τ i j| ≤ B * Real.exp (-c * |τ|) := by
    intro τ hτ i j
    rw [ouAutocov_of_nonneg A S0 hτ, abs_of_nonneg hτ]
    simpa using hb τ hτ i j
  refine ⟨B, c, hB, hc, fun τ i j => ?_⟩
  rcases le_total 0 τ with h | h
  · exact hpos τ h i j
  · have h1 := hpos (-τ) (by linarith) j i
    rwa [ouAutocov_neg (ou_transpose_of_posDef hS0), transpose_apply, abs_neg] at h1

/-- Entries of `t ↦ M exp(tA) N` are continuous. -/
theorem ou_continuous_entry (M A N : Matrix n n ℝ) (i j : n) :
    Continuous fun t : ℝ => (M * NormedSpace.exp (t • A) * N) i j :=
  continuous_iff_continuousAt.mpr fun t => (ou_hasDerivAt_entry M A N i j t).continuousAt

/-- Entries of `R` are continuous. -/
theorem ouAutocov_continuous (A S0 : Matrix n n ℝ) (i j : n) :
    Continuous fun τ => ouAutocov A S0 τ i j := by
  have h1 : Continuous fun τ : ℝ => (NormedSpace.exp (τ • A) * S0) i j := by
    simpa using ou_continuous_entry 1 A S0 i j
  have h2 : Continuous fun τ : ℝ => (S0 * NormedSpace.exp ((-τ) • Aᵀ)) i j := by
    have h := (ou_continuous_entry S0 Aᵀ 1 i j).comp continuous_neg
    simpa [Function.comp_def] using h
  have h3 : (fun τ => ouAutocov A S0 τ i j) = fun τ : ℝ => if 0 ≤ τ then
      (NormedSpace.exp (τ • A) * S0) i j else (S0 * NormedSpace.exp ((-τ) • Aᵀ)) i j := by
    funext τ
    rw [ouAutocov]
    split_ifs <;> rfl
  rw [h3]
  refine Continuous.if_le h1 h2 continuous_const continuous_id fun τ hτ => ?_
  rw [← hτ]
  simp

/-- Entries of `R` are integrable. -/
theorem ouAutocov_integrable (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) (i j : n) :
    Integrable fun τ => ouAutocov A S0 τ i j := by
  obtain ⟨B, c, _, hc, hb⟩ := ouAutocov_decay A D S0 hS0 hD hLyap
  have hE : Integrable fun τ : ℝ => B * Real.exp (-c * |τ|) := by
    have h : HalfLineDecay (fun t => B * Real.exp (-c * t)) |B| c :=
      ⟨by fun_prop, fun t _ => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]⟩
    exact halfLine_integrable_comp_abs hc h
  exact hE.mono' (ouAutocov_continuous A S0 i j).aestronglyMeasurable
    (Eventually.of_forall fun τ => by rw [Real.norm_eq_abs]; exact hb τ i j)

/-- `Im S(ω)ᵢⱼ = -2 ∫₀^∞ hᵢⱼ(t) sin(ωt) dt` with `h = ½ (exp(tA) S0 - S0 exp(tAᵀ))`. -/
theorem ou_imPart_eq (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) (i j : n) (w : ℝ) :
    imPart (crossSpectrum (ouAutocov A S0) w) i j =
      -2 * ∫ t in Ioi (0 : ℝ), antiPart (NormedSpace.exp (t • A) * S0) i j * Real.sin (w * t) := by
  have hRi := ouAutocov_integrable A D S0 hS0 hD hLyap i j
  have hsin : Integrable fun τ : ℝ => ouAutocov A S0 τ i j * Real.sin (w * τ) :=
    hRi.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun t => by
      simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (w * t))
  have hexp : Integrable fun τ : ℝ =>
      (ouAutocov A S0 τ i j : ℂ) * Complex.exp (-(Complex.I * w * τ)) := integrable_mul_cexp hRi w
  have h1 : imPart (crossSpectrum (ouAutocov A S0) w) i j =
      -∫ τ : ℝ, ouAutocov A S0 τ i j * Real.sin (w * τ) := by
    simp only [imPart, crossSpectrum, Matrix.map_apply, Matrix.of_apply]
    rw [← integral_neg]
    have h := Complex.imCLM.integral_comp_comm hexp
    simp only [Complex.imCLM_apply] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    have harg : -(Complex.I * w * τ) = ((-(w * τ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    change ((ouAutocov A S0 τ i j : ℂ) * Complex.exp (-(Complex.I * w * τ))).im =
      -(ouAutocov A S0 τ i j * Real.sin (w * τ))
    rw [harg, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg, mul_neg]
  have h2 : ∫ τ : ℝ, ouAutocov A S0 τ i j * Real.sin (w * τ) =
      (∫ τ in Ioi (0 : ℝ), ouAutocov A S0 (-τ) i j * Real.sin (w * -τ)) +
        ∫ τ in Ioi (0 : ℝ), ouAutocov A S0 τ i j * Real.sin (w * τ) := by
    rw [integral_comp_neg_Ioi (0 : ℝ) fun τ => ouAutocov A S0 τ i j * Real.sin (w * τ), neg_zero,
      intervalIntegral.integral_Iic_add_Ioi hsin.integrableOn hsin.integrableOn]
  have hneg : IntegrableOn (fun τ : ℝ => ouAutocov A S0 (-τ) i j * Real.sin (w * -τ)) (Ioi 0) :=
    hsin.comp_neg.integrableOn
  rw [h1, h2, ← integral_add hneg hsin.integrableOn, ← integral_const_mul, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
  have hT := ou_transpose_of_posDef hS0
  simp only [ouAutocov_neg hT, ouAutocov_of_nonneg A S0 (le_of_lt hτ), antiPart, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, mul_neg, Real.sin_neg]
  ring

/-- The sum rule for each entry of the Ornstein–Uhlenbeck cross-spectral density. -/
theorem ou_sum_rule_entry (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) (i j : n) :
    IntegrableOn (fun w => w * imPart (crossSpectrum (ouAutocov A S0) w) i j) (Ioi 0) ∧
      ∫ w in Ioi (0 : ℝ), w * imPart (crossSpectrum (ouAutocov A S0) w) i j =
        -Real.pi * qDrift A S0 i j := by
  obtain ⟨C, c, hC, hc, hA⟩ := ou_exp_decay A D S0 hS0 hD hLyap
  -- `g M` is the antisymmetrized entry of `M exp(tA) S0`
  set g : Matrix n n ℝ → ℝ → ℝ := fun M t =>
    (1 / 2 : ℝ) * ((M * NormedSpace.exp (t • A) * S0) i j -
      (M * NormedSpace.exp (t • A) * S0) j i) with hg
  have hgd : ∀ M t, HasDerivAt (g M) (g (M * A) t) t := fun M t =>
    ((ou_hasDerivAt_entry M A S0 i j t).sub (ou_hasDerivAt_entry M A S0 j i t)).const_mul _
  have hgb : ∀ M, ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 ≤ t → |g M t| ≤ B * Real.exp (-c * t) := fun M => by
    obtain ⟨B, hB, hb⟩ := ou_sandwich_decay hC hA M S0
    refine ⟨B, hB, fun t ht => ?_⟩
    have h1 := hb t ht i j
    have h2 := hb t ht j i
    simp only [hg, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h3 := abs_sub ((M * NormedSpace.exp (t • A) * S0) i j)
      ((M * NormedSpace.exp (t • A) * S0) j i)
    linarith
  obtain ⟨B0, hB0, b0⟩ := hgb 1
  obtain ⟨B1, hB1, b1⟩ := hgb (1 * A)
  obtain ⟨B2, hB2, b2⟩ := hgb (1 * A * A)
  obtain ⟨B3, hB3, b3⟩ := hgb (1 * A * A * A)
  set B := B0 + B1 + B2 + B3 with hBdef
  have mk : ∀ M (B' : ℝ), B' ≤ B → (∀ t, 0 ≤ t → |g M t| ≤ B' * Real.exp (-c * t)) →
      HalfLineDecay (g M) B c := fun M B' hle hb' =>
    ⟨continuous_iff_continuousAt.mpr fun t => (hgd M t).continuousAt, fun t ht =>
      (hb' t ht).trans (by gcongr)⟩
  have h00 : g 1 0 = 0 := by
    have hT := ou_transpose_of_posDef hS0
    have : S0 i j = S0 j i := by rw [← transpose_apply S0 j i, hT]
    simp [hg, this]
  have hrule := halfLine_sum_rule hc (hgd 1) (hgd (1 * A)) (hgd (1 * A * A))
    (mk 1 B0 (by linarith) b0) (mk _ B1 (by linarith) b1) (mk _ B2 (by linarith) b2)
    (mk _ B3 (by linarith) b3) h00
  have hanti : ∀ t, antiPart (NormedSpace.exp (t • A) * S0) i j = g 1 t := fun t => by
    simp only [antiPart, hg, Matrix.one_mul, Matrix.smul_apply, Matrix.sub_apply, transpose_apply,
      smul_eq_mul]
  have hIm : ∀ w, w * imPart (crossSpectrum (ouAutocov A S0) w) i j =
      -2 * (w * ∫ t in Ioi (0 : ℝ), g 1 t * Real.sin (w * t)) := fun w => by
    rw [ou_imPart_eq A D S0 hS0 hD hLyap i j w]
    simp only [hanti]
    ring
  have hQ : g (1 * A) 0 = qDrift A S0 i j := by
    have hT := ou_transpose_of_posDef hS0
    have h1 : (S0 * Aᵀ) i j = (A * S0) j i := by
      rw [← transpose_apply (A * S0), transpose_mul, hT]
    simp [hg, qDrift, h1]
  simp only [hIm]
  refine ⟨hrule.1.const_mul (-2), ?_⟩
  rw [integral_const_mul, hrule.2, hQ]
  ring

omit [DecidableEq n] in
/-- Entrywise integrable matrix functions have an integrable Frobenius norm. -/
theorem integrableOn_mul_frobNorm {F : ℝ → Matrix n n ℝ}
    (hF : ∀ i j, IntegrableOn (fun w => w * F w i j) (Ioi 0)) :
    IntegrableOn (fun w => w * frobNorm (F w)) (Ioi 0) := by
  have hG : IntegrableOn (fun w => ∑ i, ∑ j, |w * F w i j|) (Ioi 0) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hF i j).abs
  have hmeas : AEStronglyMeasurable (fun w => Real.sqrt (∑ i, ∑ j, (w * F w i j) ^ 2))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hF i j).aestronglyMeasurable.pow 2
  have heq : ∀ w ∈ Ioi (0 : ℝ), Real.sqrt (∑ i, ∑ j, (w * F w i j) ^ 2) = w * frobNorm (F w) := by
    intro w hw
    have h1 : ∑ i, ∑ j, (w * F w i j) ^ 2 = w ^ 2 * ∑ i, ∑ j, F w i j ^ 2 := by
      simp only [mul_pow, Finset.mul_sum]
    rw [h1, Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq (le_of_lt hw), frobNorm]
  refine (integrableOn_congr_fun heq measurableSet_Ioi).mp ?_
  refine Integrable.mono' hG hmeas (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h0 : 0 ≤ ∑ i, ∑ j, |w * F w i j| := by positivity
  refine Real.sqrt_le_iff.mpr ⟨h0, ?_⟩
  rw [← Finset.sum_product', ← Finset.sum_product']
  calc ∑ x ∈ Finset.univ ×ˢ Finset.univ, (w * F w x.1 x.2) ^ 2
      = ∑ x ∈ Finset.univ ×ˢ Finset.univ, |w * F w x.1 x.2| ^ 2 := by simp only [sq_abs]
    _ ≤ (∑ x ∈ Finset.univ ×ˢ Finset.univ, |w * F w x.1 x.2|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun x _ => abs_nonneg _

/-- Proposition 3(c), sum rule for the closed-form autocovariance. -/
theorem prop_3c_sum_rule_cov_proof (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    IntegrableOn (fun w => w * frobNorm (imPart (crossSpectrum (ouAutocov A S0) w))) (Ioi 0) ∧
      qDrift A S0 = -(1 / Real.pi) •
        Matrix.of fun i j => ∫ w in Ioi (0 : ℝ), w * imPart (crossSpectrum (ouAutocov A S0) w) i j := by
  refine ⟨integrableOn_mul_frobNorm fun i j => (ou_sum_rule_entry A D S0 hS0 hD hLyap i j).1, ?_⟩
  ext i j
  rw [Matrix.smul_apply, Matrix.of_apply, (ou_sum_rule_entry A D S0 hS0 hD hLyap i j).2, smul_eq_mul]
  have := Real.pi_ne_zero
  field_simp

end OUSumRule

section OUProcess

variable {n : Type*} [Fintype n] [DecidableEq n] {Ω : Type*} [MeasurableSpace Ω]

/-- The autocovariance function of a stationary Ornstein–Uhlenbeck process. -/
theorem ou_autocov_eq {μ : Measure Ω} {X : ℝ → Ω → n → ℝ} {A D S0 : Matrix n n ℝ}
    (hX : IsStationaryOU μ X A D S0) (hS0 : S0.PosDef) : autocov μ X = ouAutocov A S0 := by
  have hstat := hX.toIsSecondOrderStationary
  have hprod : ∀ t s i j, Integrable (fun w => X t w i * X s w j) μ := fun t s i j =>
    (hstat.memLp t i).integrable_mul (hstat.memLp s j)
  have hpos : ∀ τ, 0 ≤ τ → autocov μ X τ = NormedSpace.exp (τ • A) * S0 := fun τ hτ => by
    ext i j
    have h := hX.increment (-τ) τ hτ i j
    rw [neg_add_cancel] at h
    have hcov : secondMoment μ X (-τ) (-τ) = S0 := by
      have := hstat.shift 0 0 (-τ)
      rwa [zero_add, hX.cov_eq] at this
    have hexpand : ∀ w, (X 0 w i - (NormedSpace.exp (τ • A) *ᵥ X (-τ) w) i) * X (-τ) w j =
        X 0 w i * X (-τ) w j -
          ∑ k, NormedSpace.exp (τ • A) i k * (X (-τ) w k * X (-τ) w j) := fun w => by
      rw [sub_mul, mulVec, dotProduct, Finset.sum_mul]
      simp only [mul_assoc]
    simp_rw [hexpand] at h
    rw [integral_sub (hprod _ _ _ _) (integrable_finsetSum _ fun k _ => (hprod _ _ _ _).const_mul _),
      integral_finsetSum _ fun k _ => (hprod _ _ _ _).const_mul _] at h
    simp only [integral_const_mul] at h
    rw [Matrix.mul_apply, ← hcov]
    simp only [autocov, secondMoment, Matrix.of_apply]
    linarith
  funext τ
  rcases le_total 0 τ with h | h
  · rw [hpos τ h, ouAutocov_of_nonneg A S0 h]
  · have hT := ou_transpose_of_posDef hS0
    have h1 := autocov_neg hstat (-τ)
    have h2 := ouAutocov_neg (A := A) hT (-τ)
    rw [neg_neg] at h1 h2
    rw [h1, h2, hpos (-τ) (by linarith), ouAutocov_of_nonneg A S0 (by linarith : 0 ≤ -τ)]

/-- Proposition 3(c): autocovariance function of the stationary Ornstein–Uhlenbeck process. -/
theorem prop_3c_ou_autocov_proof (μ : Measure Ω) (X : ℝ → Ω → n → ℝ) (A D S0 : Matrix n n ℝ)
    (hX : IsStationaryOU μ X A D S0) (hS0 : S0.PosDef) (hD : D.PosDef) :
    autocov μ X = ouAutocov A S0 ∧
      (∃ C c : ℝ, 0 < c ∧ ∀ t, 0 ≤ t → ∀ i j,
        |NormedSpace.exp (t • A) i j| ≤ C * Real.exp (-c * t)) ∧
      ∀ i j, Continuous (fun τ => autocov μ X τ i j) ∧ Integrable fun τ => autocov μ X τ i j := by
  have h := ou_autocov_eq hX hS0
  obtain ⟨C, c, _, hc, hA⟩ := ou_exp_decay A D S0 hS0 hD hX.lyapunov
  refine ⟨h, ⟨C, c, hc, hA⟩, fun i j => ?_⟩
  rw [h]
  exact ⟨ouAutocov_continuous A S0 i j, ouAutocov_integrable A D S0 hS0 hD hX.lyapunov i j⟩

/-- Proposition 3(c), sum rule for a stationary Ornstein–Uhlenbeck process. -/
theorem prop_3c_sum_rule_proof (μ : Measure Ω) (X : ℝ → Ω → n → ℝ) (A D S0 : Matrix n n ℝ)
    (hX : IsStationaryOU μ X A D S0) (hS0 : S0.PosDef) (hD : D.PosDef) :
    IntegrableOn (fun w => w * frobNorm (imPart (crossSpectrum (autocov μ X) w))) (Ioi 0) ∧
      qDrift A S0 = -(1 / Real.pi) •
        Matrix.of fun i j => ∫ w in Ioi (0 : ℝ), w * imPart (crossSpectrum (autocov μ X) w) i j := by
  rw [ou_autocov_eq hX hS0]
  exact prop_3c_sum_rule_cov_proof A D S0 hS0 hD hX.lyapunov

end OUProcess

end SpikingTimeAsymmetry

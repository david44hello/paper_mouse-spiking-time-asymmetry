-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Defs.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix MeasureTheory ProbabilityTheory InformationTheory WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

noncomputable section

variable {n : Type*} [Fintype n]

/- Density of the standard product, obtained first on measurable rectangles. -/

private def prodPdf (x : n → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 1 (x i)

private lemma prodPdf_pos (x : n → ℝ) : 0 < prodPdf x :=
  Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ one_ne_zero

private lemma prodPdf_meas : Measurable (prodPdf (n := n)) := by
  unfold prodPdf
  fun_prop

private lemma pi_gaussian_density :
    (Measure.pi fun _ : n => gaussianReal 0 1) =
    volume.withDensity (fun x => ENNReal.ofReal (prodPdf x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have hi : Integrable prodPdf (Measure.pi fun i : n => volume.restrict (s i)) :=
    Integrable.fintype_prod (f := fun _ : n => gaussianPDFReal 0 1)
      fun _ => (integrable_gaussianPDFReal _ _).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (prodPdf_pos x).le)]
  unfold prodPdf
  rw [integral_fintype_prod_eq_prod (fun _ : n => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

private lemma map_density {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (g : α → ℝ≥0∞) (f : α → β) (p : β → ℝ≥0∞)
    (hf : Measurable f) (hp : Measurable p) (h : ∀ x, p (f x) = g x) :
    (μ.withDensity g).map f = (μ.map f).withDensity p := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hp hf]
  simp only [h]

variable [DecidableEq n]

private def density (R : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : ℝ≥0∞ :=
  ENNReal.ofReal (|R.det⁻¹| * prodPdf (R⁻¹ *ᵥ x))

private lemma invPdf_meas (R : Matrix n n ℝ) :
    Measurable (fun x : EuclideanSpace ℝ n => prodPdf (R⁻¹ *ᵥ x)) := by
  change Measurable (fun x => prodPdf (ofLp (toEuclideanCLM (𝕜 := ℝ) R⁻¹ x)))
  exact prodPdf_meas.comp ((PiLp.volume_preserving_ofLp n).measurable.comp
    (toEuclideanCLM (𝕜 := ℝ) R⁻¹).continuous.measurable)

private lemma density_meas (R : Matrix n n ℝ) : Measurable (density R) :=
  (measurable_const.mul (invPdf_meas R)).ennreal_ofReal

private lemma density_pos {R : Matrix n n ℝ} (hr : R.det ≠ 0) (x : EuclideanSpace ℝ n) :
    0 < density R x :=
  ENNReal.ofReal_pos.mpr (mul_pos (abs_pos.mpr (inv_ne_zero hr)) (prodPdf_pos _))

/- Transport from the standard law by the invertible linear map R. -/
private lemma transport_gaussian {R : Matrix n n ℝ} (hr : R.det ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ n)).map (toEuclideanCLM (𝕜 := ℝ) R) =
      volume.withDensity (density R) := by
  let f := toEuclideanCLM (𝕜 := ℝ) R
  let T := (⇑f) ∘ (toLp 2)
  have ht : Measurable T := f.continuous.measurable.comp (PiLp.volume_preserving_toLp n).measurable
  have hm : (volume : Measure (n → ℝ)).map T =
      ENNReal.ofReal |R.det⁻¹| • (volume : Measure (EuclideanSpace ℝ n)) := by
    unfold T
    rw [← Measure.map_map f.continuous.measurable
      (PiLp.volume_preserving_toLp n).measurable, (PiLp.volume_preserving_toLp n).map_eq]
    change Measure.map (R.toLpLin 2 2) volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (by rw [LinearMap.det_toLpLin]; exact hr), LinearMap.det_toLpLin]
  let p := fun x : EuclideanSpace ℝ n => ENNReal.ofReal (prodPdf (R⁻¹ *ᵥ x))
  have hp : Measurable p := (invPdf_meas R).ennreal_ofReal
  have hcomp : ∀ x, p (T x) = ENNReal.ofReal (prodPdf x) := by
    intro x
    change ENNReal.ofReal (prodPdf (R⁻¹ *ᵥ R *ᵥ x)) = _
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr), one_mulVec]
  rw [← map_pi_eq_stdGaussian, pi_gaussian_density,
    Measure.map_map f.continuous.measurable (PiLp.volume_preserving_toLp n).measurable,
    map_density _ _ T p ht hp hcomp, hm, withDensity_smul_measure, ← withDensity_smul _ hp]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, density, p, ENNReal.ofReal_mul (abs_nonneg _)]

private lemma root_props {S : Matrix n n ℝ} (hs : S.PosDef) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S ∧ CFC.sqrt S * CFC.sqrt S = S ∧ (CFC.sqrt S).det ≠ 0 := by
  have hsq := CFC.sqrt_mul_sqrt_self S hs.posSemidef.nonneg
  have hh := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at hh
  refine ⟨hh, hsq, ?_⟩
  exact left_ne_zero_of_mul (show (CFC.sqrt S).det * (CFC.sqrt S).det ≠ 0 by
    rw [← det_mul, hsq]
    exact hs.det_pos.ne')

private lemma gaussian_density {S : Matrix n n ℝ} (hs : S.PosDef) :
    multivariateGaussian 0 S = volume.withDensity (density (CFC.sqrt S)) := by
  simp only [multivariateGaussian, zero_add]
  exact transport_gaussian (root_props hs).2.2

private def quad (M : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : ℝ := x ⬝ᵥ M *ᵥ x

omit [DecidableEq n] in
private lemma log_prodPdf (y : n → ℝ) :
    Real.log (prodPdf y) = Fintype.card n * Real.log (Real.sqrt (2 * Real.pi))⁻¹ -
      (y ⬝ᵥ y) / 2 := by
  have hl (t : ℝ) : Real.log (gaussianPDFReal 0 1 t) =
      Real.log (Real.sqrt (2 * Real.pi))⁻¹ - t * t / 2 := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, sq]
    ring
  unfold prodPdf
  rw [Real.log_prod (fun _ _ => (gaussianPDFReal_pos _ _ _ one_ne_zero).ne')]
  simp only [hl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, dotProduct, Finset.sum_div]

private lemma log_density {S : Matrix n n ℝ} (hs : S.PosDef) (x : EuclideanSpace ℝ n) :
    Real.log (density (CFC.sqrt S) x).toReal =
      Fintype.card n * Real.log (Real.sqrt (2 * Real.pi))⁻¹ -
      (Real.log S.det + quad S⁻¹ x) / 2 := by
  obtain ⟨hsym, hsq, hu⟩ := root_props hs
  let R := CFC.sqrt S
  have hdet : Real.log S.det = 2 * Real.log R.det := by
    rw [show S.det = R.det * R.det by rw [← det_mul, hsq], Real.log_mul hu hu, two_mul]
  have hq : quad S⁻¹ x = (R⁻¹ *ᵥ x) ⬝ᵥ (R⁻¹ *ᵥ x) := by
    have hinv : S⁻¹ = R⁻¹ * R⁻¹ := by rw [← Matrix.mul_inv_rev, hsq]
    have ht : R⁻¹ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hsym]
    unfold quad
    rw [hinv, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ht]
  unfold density
  rw [ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (prodPdf_pos _).le),
    Real.log_mul (abs_pos.mpr (inv_ne_zero hu)).ne' (prodPdf_pos _).ne',
    Real.log_abs, Real.log_inv, log_prodPdf, hdet, hq]
  unfold R
  ring

private lemma gaussian_ac {S T : Matrix n n ℝ} (hs : S.PosDef) (ht : T.PosDef) :
    multivariateGaussian 0 S ≪ multivariateGaussian 0 T := by
  rw [gaussian_density hs, gaussian_density ht]
  exact (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous' (density_meas _).aemeasurable
      (ae_of_all _ fun x => (density_pos (root_props ht).2.2 x).ne'))

private lemma gaussian_llr {S T : Matrix n n ℝ} (hs : S.PosDef) (ht : T.PosDef) :
    llr (multivariateGaussian 0 S) (multivariateGaussian 0 T) =ᵐ[multivariateGaussian 0 S]
      fun x => (1 / 2 : ℝ) * (quad T⁻¹ x - quad S⁻¹ x + Real.log (T.det / S.det)) := by
  have ha : multivariateGaussian 0 S ≪ volume := by
    rw [gaussian_density hs]
    exact withDensity_absolutelyContinuous _ _
  have hr := Measure.rnDeriv_withDensity_right (multivariateGaussian 0 S) volume
    (density_meas (CFC.sqrt T)).aemeasurable
    (ae_of_all _ fun x => (density_pos (root_props ht).2.2 x).ne')
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  have hl : (multivariateGaussian 0 S).rnDeriv volume =ᵐ[volume] density (CFC.sqrt S) := by
    rw [gaussian_density hs]
    exact Measure.rnDeriv_withDensity _ (density_meas _)
  rw [← gaussian_density ht] at hr
  filter_upwards [ha.ae_eq hr, ha.ae_eq hl] with x hrx hlx
  have hreal {M : Matrix n n ℝ} (hm : M.PosDef) :
      (density (CFC.sqrt M) x).toReal ≠ 0 :=
    (ENNReal.toReal_pos (density_pos (root_props hm).2.2 x).ne' ENNReal.ofReal_ne_top).ne'
  rw [llr, hrx, hlx, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Real.log_mul (inv_ne_zero (hreal ht)) (hreal hs), Real.log_inv,
    log_density ht, log_density hs, Real.log_div ht.det_pos.ne' hs.det_pos.ne']
  ring

/- Coordinates have finite second moments. Integrating the quadratic form amounts to
contracting its coefficients with the covariance matrix. -/

private lemma coord_L2 (S : Matrix n n ℝ) (i : n) :
    MemLp (fun x : EuclideanSpace ℝ n => x i) 2 (multivariateGaussian 0 S) :=
  (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S)).continuousLinearMap_comp
    (EuclideanSpace.proj (𝕜 := ℝ) i)

private lemma coord_mean (S : Matrix n n ℝ) (i : n) :
    ∫ x, x i ∂(multivariateGaussian 0 S) = 0 := by
  rw [← EuclideanSpace.coe_proj ℝ, ContinuousLinearMap.integral_comp_id_comm
    IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]

private lemma coord_product {S : Matrix n n ℝ} (hs : S.PosDef) (i j : n) :
    ∫ x, x i * x j ∂(multivariateGaussian 0 S) = S i j := by
  have h := covariance_eval_multivariateGaussian (μ := 0) hs.posSemidef i j
  rw [covariance_eq_sub (coord_L2 S i) (coord_L2 S j), coord_mean, zero_mul, sub_zero] at h
  exact h

omit [DecidableEq n] in
private lemma quad_sum (M : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quad M x = ∑ i, ∑ j, M i j * (x j * x i) := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma quad_moment {S : Matrix n n ℝ} (hs : S.PosDef) (M : Matrix n n ℝ) :
    Integrable (quad M) (multivariateGaussian 0 S) ∧
    ∫ x, quad M x ∂(multivariateGaussian 0 S) = (M * S).trace := by
  have hi (i j : n) :
      Integrable (fun x => M i j * (x j * x i)) (multivariateGaussian 0 S) :=
    ((coord_L2 S j).integrable_mul (coord_L2 S i)).const_mul _
  have hj (i : n) :
      Integrable (fun x => ∑ j, M i j * (x j * x i)) (multivariateGaussian 0 S) :=
    integrable_finsetSum _ fun j _ => hi i j
  rw [show quad M = fun x => ∑ i, ∑ j, M i j * (x j * x i) from funext (quad_sum M)]
  refine ⟨integrable_finsetSum _ fun i _ => hj i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hj i)]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, coord_product hs]

/-- The Kullback–Leibler divergence of two nondegenerate centered Gaussian laws in
finite dimensions, with the logarithm in base e. -/
theorem gaussianKL_closedForm (S1 S2 : Matrix n n ℝ) (h1 : S1.PosDef) (h2 : S2.PosDef) :
    klDiv (multivariateGaussian 0 S1) (multivariateGaussian 0 S2) =
      ENNReal.ofReal (gaussKL S1 S2) := by
  obtain ⟨hi1, hm1⟩ := quad_moment h1 S1⁻¹
  obtain ⟨hi2, hm2⟩ := quad_moment h1 S2⁻¹
  rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h1.isUnit), trace_one] at hm1
  have heq := gaussian_llr h1 h2
  have hi := (((hi2.sub hi1).add (integrable_const (Real.log (S2.det / S1.det)))).const_mul
    (1 / 2 : ℝ)).congr heq.symm
  rw [klDiv_of_ac_of_integrable (gaussian_ac h1 h2) hi, integral_congr_ae heq,
    integral_const_mul, integral_add (hi2.sub' hi1) (integrable_const _),
    integral_sub hi2 hi1, hm1, hm2, integral_const, gaussKL]
  simp

end

end SpikingTimeAsymmetry

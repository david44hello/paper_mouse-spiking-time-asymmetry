-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Defs
public import SpikingTimeAsymmetry.Proofs.GaussianKL
public import SpikingTimeAsymmetry.Proofs.PairAlgebra
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace SpikingTimeAsymmetry
open Matrix MeasureTheory ProbabilityTheory InformationTheory WithLp Filter
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/- A measurable embedding preserves the divergence. A common, mutually singular
summand contributes zero to it. -/
section Laws

variable {α : Type*} [MeasurableSpace α] {μ ν ρ : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

private lemma mix_kl_map (hac : μ ≪ ν) {f : α → α} (hf : MeasurableEmbedding f) :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  rw [klDiv_eq_lintegral_klFun_of_ac (hac.map hf.measurable),
    klDiv_eq_lintegral_klFun_of_ac hac, hf.lintegral_map]
  apply lintegral_congr_ae
  filter_upwards [hf.rnDeriv_map μ ν] with x hx
  rw [hx]

private lemma mix_kl_add (hac : μ ≪ ν) (hs : ρ ⟂ₘ ν) :
    klDiv (μ + ρ) (ν + ρ) = klDiv μ ν := by
  have hm : μ ⟂ₘ ρ := hs.symm.mono_ac hac Measure.AbsolutelyContinuous.rfl
  have h₁ : (μ + ρ).rnDeriv (ν + ρ) =ᵐ[ν] μ.rnDeriv ν :=
    (Measure.rnDeriv_add_right_of_mutuallySingular hs.symm).trans
      (Measure.rnDeriv_add_of_mutuallySingular _ _ _ hs)
  have h₂ : (μ + ρ).rnDeriv (ν + ρ) =ᵐ[ρ] 1 := by
    rw [add_comm μ ρ, add_comm ν ρ]
    exact (Measure.rnDeriv_add_right_of_mutuallySingular hs).trans
      ((Measure.rnDeriv_add_of_mutuallySingular _ _ _ hm).trans (Measure.rnDeriv_self ρ))
  rw [klDiv_eq_lintegral_klFun_of_ac (hac.add Measure.AbsolutelyContinuous.rfl),
    klDiv_eq_lintegral_klFun_of_ac hac, lintegral_add_measure]
  refine (congrArg₂ (· + ·) (lintegral_congr_ae ?_) (show
    ∫⁻ x, ENNReal.ofReal (klFun (((μ + ρ).rnDeriv (ν + ρ)) x).toReal) ∂ρ = 0 from ?_)).trans
    (add_zero _)
  · filter_upwards [h₁] with x hx
    rw [hx]
  · rw [← lintegral_zero (μ := ρ)]
    apply lintegral_congr_ae
    filter_upwards [h₂] with x hx
    simp [hx, klFun_one]

private lemma mix_kl_scaled (hac : μ ≪ ν) (hs : ρ ⟂ₘ ν) {ε : ℝ} (hε : 0 < ε) :
    klDiv (ENNReal.ofReal ε • μ + ρ) (ENNReal.ofReal ε • ν + ρ) =
      ENNReal.ofReal ε * klDiv μ ν := by
  have hsing : ρ ⟂ₘ ENNReal.ofReal ε • ν := (hs.symm.smul _).symm
  rw [ENNReal.ofReal_eq_coe_nnreal hε.le, Measure.coe_nnreal_smul,
    Measure.coe_nnreal_smul] at *
  rw [mix_kl_add (hac.smul _) hsing, klDiv_smul_same]

end Laws

/- The atom is disjoint from a rescaled nondegenerate Gaussian as soon as there is
at least one coordinate. A single one-dimensional marginal suffices. -/
private lemma mix_zero_singular [Nonempty n] {S : Matrix n n ℝ} (hs : S.PosDef)
    {c : ℝ} (hc : c ≠ 0) :
    Measure.dirac 0 ⟂ₘ (multivariateGaussian 0 S).map (fun x => c • x) := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have he := measurePreserving_eval_multivariateGaussian (μ := 0) (i := i) hs.posSemidef
  have hn : (S i i).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs.diag_pos).ne'
  have hz := he.measure_preimage (MeasurableSet.singleton (0 : ℝ)).nullMeasurableSet
  rw [@measure_singleton _ _ _ (nullSingletonClass_gaussianReal hn)] at hz
  refine ⟨{0}ᶜ, (MeasurableSet.singleton _).compl, by simp, ?_⟩
  rw [compl_compl, Measure.map_apply (by fun_prop) (MeasurableSet.singleton _)]
  refine measure_mono_null ?_ hz
  intro x hx
  have hx' : c • x = 0 := hx
  have : x = 0 := (smul_eq_zero.mp hx').resolve_left hc
  simp [this]

private lemma mix_second {S : Matrix n n ℝ} (hs : S.PosDef) (ε : ℝ) (hε : 0 < ε) (i j : n) :
    ∫ x, x i * x j ∂(ENNReal.ofReal ε •
      (multivariateGaussian 0 S).map (fun x => (Real.sqrt ε)⁻¹ • x) +
      ENNReal.ofReal (1 - ε) • Measure.dirac 0) = S i j := by
  let μ := multivariateGaussian 0 S
  let c := (Real.sqrt ε)⁻¹
  let f : EuclideanSpace ℝ n → ℝ := fun x => x i * x j
  have hL (k : n) : MemLp (fun x : EuclideanSpace ℝ n => x k) 2 μ :=
    (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) k)
  have hm (k : n) : ∫ x, x k ∂μ = 0 := by
    unfold μ
    rw [← EuclideanSpace.coe_proj ℝ, ContinuousLinearMap.integral_comp_id_comm
      IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]
  have hmoment : ∫ x, f x ∂μ = S i j := by
    have hh := covariance_eval_multivariateGaussian (μ := 0) hs.posSemidef i j
    rw [covariance_eq_sub (hL i) (hL j), hm, zero_mul, sub_zero] at hh
    exact hh
  have hi : Integrable f μ := (hL i).integrable_mul (hL j)
  have hf : Measurable f := by unfold f; fun_prop
  have hc : Measurable (fun x : EuclideanSpace ℝ n => c • x) := by fun_prop
  have hcomp : f ∘ (fun x => c • x) = fun x => c ^ 2 * f x := by
    funext x
    simp only [Function.comp_apply, f, PiLp.smul_apply, smul_eq_mul]
    ring
  have him : Integrable f (μ.map (fun x => c • x)) := by
    rw [integrable_map_measure hf.aestronglyMeasurable hc.aemeasurable, hcomp]
    exact hi.const_mul _
  have hd : Integrable f (Measure.dirac 0) := integrable_dirac (by simp)
  change ∫ x, f x ∂(ENNReal.ofReal ε • μ.map (fun x => c • x) +
    ENNReal.ofReal (1 - ε) • Measure.dirac 0) = _
  rw [integral_add_measure (him.smul_measure ENNReal.ofReal_ne_top)
      (hd.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, show f 0 = 0 by simp [f],
    smul_zero, add_zero, ENNReal.toReal_ofReal hε.le, smul_eq_mul,
    integral_map hc.aemeasurable hf.aestronglyMeasurable]
  change ε * (∫ x, (f ∘ (fun x => c • x)) x ∂μ) = _
  rw [hcomp, integral_const_mul, hmoment, show c ^ 2 = ε⁻¹ by
    rw [show c = (Real.sqrt ε)⁻¹ from rfl, inv_pow, Real.sq_sqrt hε.le]]
  exact mul_inv_cancel_left₀ hε.ne' _

private def reversePair (x : EuclideanSpace ℝ (n ⊕ n)) : EuclideanSpace ℝ (n ⊕ n) :=
  toLp 2 (fun i => x (Sum.swap i))

omit [DecidableEq n] [Fintype n] in
private lemma mix_reverse_meas : Measurable (reversePair (n := n)) := by
  unfold reversePair
  fun_prop

omit [DecidableEq n] in
private lemma mix_reverse_inner (x t : EuclideanSpace ℝ (n ⊕ n)) :
    ⟪reversePair x, t⟫ = ⟪x, reversePair t⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Fintype.sum_equiv (Equiv.sumComm n n) _ _ fun i => by
    simp [reversePair]

private lemma mix_reverse_vec (t : EuclideanSpace ℝ (n ⊕ n)) :
    (reversePair t).ofLp = swapP *ᵥ t := by
  rw [swapP, fromBlocks_mulVec]
  funext i
  cases i <;> simp [reversePair]

private lemma mix_posB {S0 St : Matrix n n ℝ} (h : (gammaF S0 St).PosDef) :
    (gammaB (gammaF S0 St)).PosDef := by
  have hs := h.submatrix (Equiv.sumComm n n).injective
  simpa [gammaB, gammaF, swapP, fromBlocks_multiply, Equiv.sumComm_apply,
    fromBlocks_submatrix_sum_swap_sum_swap] using hs

private lemma mix_gaussian_reversed {S0 St : Matrix n n ℝ} (h : (gammaF S0 St).PosDef) :
    (multivariateGaussian 0 (gammaF S0 St)).map reversePair =
      multivariateGaussian 0 (gammaB (gammaF S0 St)) := by
  apply Measure.ext_of_charFun
  funext t
  have hcf : charFun ((multivariateGaussian 0 (gammaF S0 St)).map reversePair) t =
      charFun (multivariateGaussian 0 (gammaF S0 St)) (reversePair t) := by
    rw [charFun_apply, charFun_apply, integral_map mix_reverse_meas.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    simp only [mix_reverse_inner]
  have ht : (swapP : Matrix (n ⊕ n) (n ⊕ n) ℝ)ᵀ = swapP := by
    simp [swapP, fromBlocks_transpose]
  have hq : (reversePair t).ofLp ⬝ᵥ gammaF S0 St *ᵥ (reversePair t).ofLp =
      t.ofLp ⬝ᵥ gammaB (gammaF S0 St) *ᵥ t.ofLp := by
    rw [mix_reverse_vec, gammaB, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec t.ofLp,
      ← mulVec_transpose, ht]
  rw [hcf, charFun_multivariateGaussian h.posSemidef,
    charFun_multivariateGaussian (mix_posB h).posSemidef, hq]
  simp

theorem setup_mixture_counterexample_proof (S0 St : Matrix n n ℝ) (h : (gammaF S0 St).PosDef)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let mix : Matrix (n ⊕ n) (n ⊕ n) ℝ → Measure (EuclideanSpace ℝ (n ⊕ n)) := fun G =>
      ENNReal.ofReal ε • (multivariateGaussian 0 G).map (fun x => (Real.sqrt ε)⁻¹ • x) +
        ENNReal.ofReal (1 - ε) • Measure.dirac 0
    let rev : EuclideanSpace ℝ (n ⊕ n) → EuclideanSpace ℝ (n ⊕ n) :=
      fun x => WithLp.toLp 2 (fun i => x (Sum.swap i))
    (∀ i j, ∫ x, x i * x j ∂(mix (gammaF S0 St)) = gammaF S0 St i j) ∧
    (mix (gammaF S0 St)).map rev = mix (gammaB (gammaF S0 St)) ∧
    klDiv (mix (gammaF S0 St)) (mix (gammaB (gammaF S0 St))) =
      ENNReal.ofReal (ε * pairAsym S0 St) := by
  intro mix rev
  let f := fun x : EuclideanSpace ℝ (n ⊕ n) => (Real.sqrt ε)⁻¹ • x
  have hc : (Real.sqrt ε)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hε0).ne'
  have hf : MeasurableEmbedding f := (Homeomorph.smulOfNeZero _ hc).measurableEmbedding
  have hr : Measurable rev := mix_reverse_meas
  have hflip : (multivariateGaussian 0 (gammaF S0 St)).map rev =
      multivariateGaussian 0 (gammaB (gammaF S0 St)) := mix_gaussian_reversed h
  refine ⟨mix_second h ε hε0, ?_, ?_⟩
  · have hz : rev 0 = 0 := rfl
    have hcomm : rev ∘ f = f ∘ rev := rfl
    unfold mix
    rw [Measure.map_add _ _ hr, Measure.map_smul _ hr.aemeasurable,
      Measure.map_smul _ hr.aemeasurable, Measure.map_dirac, hz,
      Measure.map_map hr hf.measurable, hcomm, ← Measure.map_map hf.measurable hr, hflip]
  · have hkl := prop_1a_klDiv_proof S0 St h
    have hac := (klDiv_ne_top_iff.mp (hkl ▸ ENNReal.ofReal_ne_top :
      klDiv (multivariateGaussian 0 (gammaF S0 St))
        (multivariateGaussian 0 (gammaB (gammaF S0 St))) ≠ ∞)).1
    let ρ : Measure (EuclideanSpace ℝ (n ⊕ n)) := ENNReal.ofReal (1 - ε) • Measure.dirac 0
    have hρ : IsFiniteMeasure ρ := by
      unfold ρ
      rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hε1.le), Measure.coe_nnreal_smul]
      infer_instance
    have hm (G : Matrix (n ⊕ n) (n ⊕ n) ℝ) : IsFiniteMeasure (mix G) := by
      change IsFiniteMeasure (ENNReal.ofReal ε • (multivariateGaussian 0 G).map f + ρ)
      rw [ENNReal.ofReal_eq_coe_nnreal hε0.le, Measure.coe_nnreal_smul]
      infer_instance
    cases isEmpty_or_nonempty n with
    | inl hempty =>
      have heq : gammaB (gammaF S0 St) = gammaF S0 St := by
        ext i j
        exact isEmptyElim i
      have hzero : pairAsym S0 St = 0 := by
        rw [prop_1a_trace_form_proof _ _ h, heq, sub_self, Matrix.mul_zero,
          trace_zero, mul_zero]
      rw [heq, klDiv_self, hzero, mul_zero, ENNReal.ofReal_zero]
    | inr hne =>
      have hs : ρ ⟂ₘ (multivariateGaussian 0 (gammaB (gammaF S0 St))).map f :=
        (mix_zero_singular (mix_posB h) hc).smul _
      unfold mix
      rw [mix_kl_scaled (hac.map hf.measurable) hs hε0, mix_kl_map hac hf, hkl,
        ENNReal.ofReal_mul hε0.le]

/-- Reindexing the coordinates of a centered Gaussian vector reindexes its covariance. -/
private lemma mix_gaussian_reindexed {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (e : ι ≃ ι) :
    (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ ι => WithLp.toLp 2 fun i => x (e i)) =
      multivariateGaussian 0 (S.submatrix e e) := by
  have hm : Measurable (fun x : EuclideanSpace ℝ ι =>
      (WithLp.toLp 2 fun i => x (e i) : EuclideanSpace ℝ ι)) := by fun_prop
  have hS' : (S.submatrix e e).PosDef := hS.submatrix e.injective
  apply Measure.ext_of_charFun
  funext t
  have hinner : ∀ x : EuclideanSpace ℝ ι,
      ⟪(WithLp.toLp 2 fun i => x (e i) : EuclideanSpace ℝ ι), t⟫ =
        ⟪x, (WithLp.toLp 2 fun i => t (e.symm i) : EuclideanSpace ℝ ι)⟫ := fun x => by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Fintype.sum_equiv e _ _ fun i => by simp
  have hcf : charFun ((multivariateGaussian 0 S).map fun x : EuclideanSpace ℝ ι =>
      (WithLp.toLp 2 fun i => x (e i) : EuclideanSpace ℝ ι)) t =
      charFun (multivariateGaussian 0 S) (WithLp.toLp 2 fun i => t (e.symm i)) := by
    rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    simp only [hinner]
  have hquad : (fun i => t (e.symm i)) ⬝ᵥ (S *ᵥ fun i => t (e.symm i)) =
      t.ofLp ⬝ᵥ (S.submatrix e e *ᵥ t.ofLp) := by
    simp only [dotProduct, mulVec, submatrix_apply]
    refine (Fintype.sum_equiv e _ _ fun i => ?_).symm
    rw [Equiv.symm_apply_apply]
    congr 1
    exact Fintype.sum_equiv e _ _ fun j => by rw [Equiv.symm_apply_apply]
  rw [hcf, charFun_multivariateGaussian hS.posSemidef, charFun_multivariateGaussian hS'.posSemidef]
  simp only [inner_zero_right, hquad]

/-- The mixture example for trajectories of `T` time bins. -/
theorem setup_mixture_trajectory_proof {T : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix (Fin T × n) (Fin T × n) ℝ) (hS : S.PosDef) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let mix : Matrix (Fin T × n) (Fin T × n) ℝ → Measure (EuclideanSpace ℝ (Fin T × n)) := fun G =>
      ENNReal.ofReal ε • (multivariateGaussian 0 G).map (fun x => (Real.sqrt ε)⁻¹ • x) +
        ENNReal.ofReal (1 - ε) • Measure.dirac 0
    let rev : EuclideanSpace ℝ (Fin T × n) → EuclideanSpace ℝ (Fin T × n) :=
      fun x => WithLp.toLp 2 (fun i => x (Fin.rev i.1, i.2))
    let Srev : Matrix (Fin T × n) (Fin T × n) ℝ :=
      Matrix.of fun i j => S (Fin.rev i.1, i.2) (Fin.rev j.1, j.2)
    (∀ i j, ∫ x, x i * x j ∂(mix S) = S i j) ∧ (mix S).map rev = mix Srev ∧
      klDiv (mix S) (mix Srev) = ENNReal.ofReal (ε * gaussKL S Srev) ∧
      klDiv (multivariateGaussian 0 S) (multivariateGaussian 0 Srev) =
        ENNReal.ofReal (gaussKL S Srev) := by
  intro mix rev Srev
  let e : Fin T × n ≃ Fin T × n := Equiv.prodCongr Fin.revPerm (Equiv.refl n)
  have hSrev : Srev = S.submatrix e e := rfl
  have hS' : Srev.PosDef := by rw [hSrev]; exact hS.submatrix e.injective
  let f := fun x : EuclideanSpace ℝ (Fin T × n) => (Real.sqrt ε)⁻¹ • x
  have hc : (Real.sqrt ε)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hε0).ne'
  have hf : MeasurableEmbedding f := (Homeomorph.smulOfNeZero _ hc).measurableEmbedding
  have hr : Measurable rev := by unfold rev; fun_prop
  have hflip : (multivariateGaussian 0 S).map rev = multivariateGaussian 0 Srev :=
    mix_gaussian_reindexed hS e
  have hkl : klDiv (multivariateGaussian 0 S) (multivariateGaussian 0 Srev) =
      ENNReal.ofReal (gaussKL S Srev) := gaussianKL_closedForm S Srev hS hS'
  refine ⟨mix_second hS ε hε0, ?_, ?_, hkl⟩
  · have hz : rev 0 = 0 := rfl
    have hcomm : rev ∘ f = f ∘ rev := rfl
    unfold mix
    rw [Measure.map_add _ _ hr, Measure.map_smul _ hr.aemeasurable,
      Measure.map_smul _ hr.aemeasurable, Measure.map_dirac, hz,
      Measure.map_map hr hf.measurable, hcomm, ← Measure.map_map hf.measurable hr, hflip]
  · have hac := (klDiv_ne_top_iff.mp (hkl ▸ ENNReal.ofReal_ne_top :
      klDiv (multivariateGaussian 0 S) (multivariateGaussian 0 Srev) ≠ ∞)).1
    let ρ : Measure (EuclideanSpace ℝ (Fin T × n)) := ENNReal.ofReal (1 - ε) • Measure.dirac 0
    have hρ : IsFiniteMeasure ρ := by
      unfold ρ
      rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hε1.le), Measure.coe_nnreal_smul]
      infer_instance
    have hm (G : Matrix (Fin T × n) (Fin T × n) ℝ) : IsFiniteMeasure (mix G) := by
      change IsFiniteMeasure (ENNReal.ofReal ε • (multivariateGaussian 0 G).map f + ρ)
      rw [ENNReal.ofReal_eq_coe_nnreal hε0.le, Measure.coe_nnreal_smul]
      infer_instance
    cases isEmpty_or_nonempty (Fin T × n) with
    | inl hempty =>
      have heq : Srev = S := by
        ext i j
        exact isEmptyElim i
      have hzero : ENNReal.ofReal (gaussKL S S) = 0 := by
        rw [← gaussianKL_closedForm S S hS hS, klDiv_self]
      rw [heq, klDiv_self, ENNReal.ofReal_mul hε0.le, hzero, mul_zero]
    | inr hne =>
      have hs : ρ ⟂ₘ (multivariateGaussian 0 Srev).map f := (mix_zero_singular hS' hc).smul _
      unfold mix
      rw [mix_kl_scaled (hac.map hf.measurable) hs hε0, mix_kl_map hac hf, hkl,
        ENNReal.ofReal_mul hε0.le]

end

end SpikingTimeAsymmetry

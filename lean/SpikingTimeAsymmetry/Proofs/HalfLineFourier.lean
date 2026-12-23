-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# A sine-transform sum rule on the half line

Let `h` be three times differentiable on `ℝ` with `h(0) = 0`, and let `h`, `h'`, `h''`, `h'''` decay
exponentially on `[0, ∞)`. With `T(ω) = ∫₀^∞ h(t) sin(ωt) dt` this file proves that `ω ↦ ω T(ω)` is
integrable on `(0, ∞)` and that `∫₀^∞ ω T(ω) dω = (π/2) h'(0)`.

One integration by parts gives `ω T(ω) = K(ω)` with `K(ω) = ∫₀^∞ h'(t) cos(ωt) dt`. Two more give
`ω² K(ω) = -h''(0) - ∫₀^∞ h'''(t) cos(ωt) dt`, so `K(ω) = O(1/(1+ω²))` is integrable. The Fourier
transform of the even function `t ↦ h'(|t|)` is `ξ ↦ 2 K(2πξ)`, and Fourier inversion at `0` gives
the value of the integral.
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open MeasureTheory Set Filter Topology FourierTransform

/-- `f` is continuous and bounded by `C e^{-ct}` on `[0, ∞)`. -/
structure HalfLineDecay (f : ℝ → ℝ) (C c : ℝ) : Prop where
  cont : Continuous f
  bound : ∀ t, 0 ≤ t → |f t| ≤ C * Real.exp (-c * t)

namespace HalfLineDecay

variable {f : ℝ → ℝ} {C c : ℝ}

/-- A function with exponential decay times a bounded continuous function is integrable on
`(0, ∞)`. -/
theorem integrableOn_mul (hf : HalfLineDecay f C c) (hc : 0 < c) {k : ℝ → ℝ} (hk : Continuous k)
    (hk1 : ∀ t, |k t| ≤ 1) : IntegrableOn (fun t => f t * k t) (Ioi 0) := by
  have hE : IntegrableOn (fun t => C * Real.exp (-c * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hc).const_mul C
  refine Integrable.mono' hE (hf.cont.mul hk).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |f t| * |k t| ≤ |f t| * 1 := by gcongr; exact hk1 t
    _ ≤ C * Real.exp (-c * t) := by rw [mul_one]; exact hf.bound t (le_of_lt ht)

/-- A function with exponential decay times a bounded function tends to `0` at `∞`. -/
theorem tendsto_mul (hf : HalfLineDecay f C c) (hc : 0 < c) {k : ℝ → ℝ}
    (hk1 : ∀ t, |k t| ≤ 1) : Tendsto (fun t => f t * k t) atTop (𝓝 0) := by
  have hE : Tendsto (fun t : ℝ => C * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -c * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hc)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  refine squeeze_zero_norm' ?_ hE
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_mul]
  calc |f t| * |k t| ≤ |f t| * 1 := by gcongr; exact hk1 t
    _ ≤ C * Real.exp (-c * t) := by rw [mul_one]; exact hf.bound t ht

end HalfLineDecay

/-- The even extension `t ↦ g(|t|)` of a function with exponential decay is integrable on `ℝ`. -/
theorem halfLine_integrable_comp_abs {g : ℝ → ℝ} {C c : ℝ} (hc : 0 < c)
    (b : HalfLineDecay g C c) : Integrable fun t : ℝ => g |t| := by
  have hOn : IntegrableOn (fun t : ℝ => g |t|) (Ioi 0) := by
    have h := b.integrableOn_mul hc (k := fun _ => 1) continuous_const (fun _ => by simp)
    refine (integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioi).mp h
    simp [abs_of_pos (show (0 : ℝ) < t from ht)]
  have hIic : IntegrableOn (fun t : ℝ => g |t|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hOn
  have hU := hIic.union hOn
  rwa [Iic_union_Ioi, integrableOn_univ] at hU

section SumRule

variable {h h1 h2 h3 : ℝ → ℝ} {C c : ℝ}

private theorem hasDerivAt_sin_mul (w t : ℝ) :
    HasDerivAt (fun t => Real.sin (w * t)) (w * Real.cos (w * t)) t := by
  have := (Real.hasDerivAt_sin (w * t)).comp t ((hasDerivAt_id t).const_mul w)
  simpa [Function.comp_def, mul_comm] using this

private theorem hasDerivAt_cos_mul (w t : ℝ) :
    HasDerivAt (fun t => Real.cos (w * t)) (-(w * Real.sin (w * t))) t := by
  have := (Real.hasDerivAt_cos (w * t)).comp t ((hasDerivAt_id t).const_mul w)
  simpa [Function.comp_def, mul_comm] using this

/-- First integration by parts: `ω ∫₀^∞ h sin(ωt) dt = ∫₀^∞ h' cos(ωt) dt` when `h(0) = 0`. -/
theorem halfLine_sin_eq_cos (hc : 0 < c) (d0 : ∀ t, HasDerivAt h (h1 t) t)
    (b0 : HalfLineDecay h C c) (b1 : HalfLineDecay h1 C c) (h0 : h 0 = 0) (w : ℝ) :
    w * ∫ t in Ioi (0 : ℝ), h t * Real.sin (w * t) =
      ∫ t in Ioi (0 : ℝ), h1 t * Real.cos (w * t) := by
  have i1 := b0.integrableOn_mul hc (k := fun t => Real.sin (w * t)) (by fun_prop)
    (fun t => Real.abs_sin_le_one _)
  have i2 := b1.integrableOn_mul hc (k := fun t => Real.cos (w * t)) (by fun_prop)
    (fun t => Real.abs_cos_le_one _)
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => h t * Real.cos (w * t))
      (h1 t * Real.cos (w * t) - w * (h t * Real.sin (w * t))) t := by
    intro t _
    convert (d0 t).mul (hasDerivAt_cos_mul w t) using 1
    ring
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' hd (i2.sub (i1.const_mul w))
    (b0.tendsto_mul hc (fun t => Real.abs_cos_le_one _))
  rw [integral_sub i2 (i1.const_mul w), integral_const_mul] at key
  simp only [h0, zero_mul, sub_zero] at key
  linarith

/-- Two further integrations by parts:
`ω² ∫₀^∞ h' cos(ωt) dt + ∫₀^∞ h''' cos(ωt) dt = -h''(0)`. -/
theorem halfLine_cos_sq (hc : 0 < c) (d1 : ∀ t, HasDerivAt h1 (h2 t) t)
    (d2 : ∀ t, HasDerivAt h2 (h3 t) t) (b1 : HalfLineDecay h1 C c) (b2 : HalfLineDecay h2 C c)
    (b3 : HalfLineDecay h3 C c) (w : ℝ) :
    w ^ 2 * (∫ t in Ioi (0 : ℝ), h1 t * Real.cos (w * t)) +
      (∫ t in Ioi (0 : ℝ), h3 t * Real.cos (w * t)) = -h2 0 := by
  have i1 := b1.integrableOn_mul hc (k := fun t => Real.cos (w * t)) (by fun_prop)
    (fun t => Real.abs_cos_le_one _)
  have i3 := b3.integrableOn_mul hc (k := fun t => Real.cos (w * t)) (by fun_prop)
    (fun t => Real.abs_cos_le_one _)
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun t => w * (h1 t * Real.sin (w * t)) + h2 t * Real.cos (w * t))
        (w ^ 2 * (h1 t * Real.cos (w * t)) + h3 t * Real.cos (w * t)) t := by
    intro t _
    convert (((d1 t).mul (hasDerivAt_sin_mul w t)).const_mul w).add
      ((d2 t).mul (hasDerivAt_cos_mul w t)) using 1
    ring
  have ht : Tendsto (fun t => w * (h1 t * Real.sin (w * t)) + h2 t * Real.cos (w * t)) atTop
      (𝓝 0) := by
    simpa using ((b1.tendsto_mul hc (k := fun t => Real.sin (w * t))
      (fun t => Real.abs_sin_le_one _)).const_mul w).add
      (b2.tendsto_mul hc (k := fun t => Real.cos (w * t)) (fun t => Real.abs_cos_le_one _))
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((i1.const_mul (w ^ 2)).add i3) ht
  rw [integral_add (i1.const_mul (w ^ 2)) i3, integral_const_mul] at key
  simpa using key

/-- The cosine integral of a function with exponential decay is at most `C / c`. -/
theorem halfLine_cos_abs_le (hc : 0 < c) (b1 : HalfLineDecay h1 C c) (w : ℝ) :
    |∫ t in Ioi (0 : ℝ), h1 t * Real.cos (w * t)| ≤ C / c := by
  have hE : IntegrableOn (fun t => C * Real.exp (-c * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hc).const_mul C
  have hle := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun t => h1 t * Real.cos (w * t)) hE
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |h1 t| * |Real.cos (w * t)| ≤ |h1 t| * 1 := by
            gcongr; exact Real.abs_cos_le_one _
        _ ≤ C * Real.exp (-c * t) := by rw [mul_one]; exact b1.bound t (le_of_lt ht)))
  have hval : ∫ t in Ioi (0 : ℝ), C * Real.exp (-c * t) = C / c := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_iff_pos.2 hc)]
    simp [div_eq_mul_inv]
  rw [hval] at hle
  simpa [Real.norm_eq_abs] using hle

/-- The cosine transform `K(ω) = ∫₀^∞ h' cos(ωt) dt` is bounded by `M / (1 + ω²)`. -/
theorem halfLine_cos_bound (hc : 0 < c) (d1 : ∀ t, HasDerivAt h1 (h2 t) t)
    (d2 : ∀ t, HasDerivAt h2 (h3 t) t) (b1 : HalfLineDecay h1 C c) (b2 : HalfLineDecay h2 C c)
    (b3 : HalfLineDecay h3 C c) (w : ℝ) :
    |∫ t in Ioi (0 : ℝ), h1 t * Real.cos (w * t)| ≤ (C + 2 * (C / c)) * (1 + w ^ 2)⁻¹ := by
  have hp : 0 < 1 + w ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  have e := halfLine_cos_sq hc d1 d2 b1 b2 b3 w
  have k1 := halfLine_cos_abs_le hc b1 w
  have k3 := halfLine_cos_abs_le hc b3 w
  have k2 : |h2 0| ≤ C := by simpa using b2.bound 0 le_rfl
  set K := ∫ t in Ioi (0 : ℝ), h1 t * Real.cos (w * t)
  set L := ∫ t in Ioi (0 : ℝ), h3 t * Real.cos (w * t)
  have e2 : w ^ 2 * K = -h2 0 - L := by linarith
  have h5 : |K| * (1 + w ^ 2) = |K| + |w ^ 2 * K| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg w)]; ring
  have h6 : |w ^ 2 * K| ≤ |h2 0| + |L| := by
    rw [e2]
    calc |-h2 0 - L| ≤ |-h2 0| + |L| := abs_sub _ _
      _ = |h2 0| + |L| := by rw [abs_neg]
  linarith

/-- The Fourier transform of `t ↦ g(|t|)` is twice the cosine integral over the half line. -/
theorem fourier_comp_abs {g : ℝ → ℝ} (hc : 0 < c) (b : HalfLineDecay g C c)
    (hint : Integrable fun t : ℝ => g |t|) (ξ : ℝ) :
    𝓕 (fun t : ℝ => ((g |t| : ℝ) : ℂ)) ξ =
      ((2 * ∫ t in Ioi (0 : ℝ), g t * Real.cos ((2 * Real.pi * ξ) * t) : ℝ) : ℂ) := by
  have _ := b
  have _ := hc
  have hcos : Integrable fun t : ℝ => g |t| * Real.cos ((2 * Real.pi * ξ) * t) :=
    hint.mul_bdd (c := 1) (by fun_prop)
      (Eventually.of_forall fun t => by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one ((2 * Real.pi * ξ) * t))
  have hsin : Integrable fun t : ℝ => g |t| * Real.sin ((2 * Real.pi * ξ) * t) :=
    hint.mul_bdd (c := 1) (by fun_prop)
      (Eventually.of_forall fun t => by
        simpa [Real.norm_eq_abs] using Real.abs_sin_le_one ((2 * Real.pi * ξ) * t))
  have hsin0 : ∫ t : ℝ, g |t| * Real.sin ((2 * Real.pi * ξ) * t) = 0 := by
    have hneg := integral_neg_eq_self (μ := (volume : Measure ℝ))
      (fun t : ℝ => g |t| * Real.sin ((2 * Real.pi * ξ) * t))
    simp only [abs_neg, mul_neg, Real.sin_neg, integral_neg] at hneg
    linarith
  have hcos2 : ∫ t : ℝ, g |t| * Real.cos ((2 * Real.pi * ξ) * t) =
      2 * ∫ t in Ioi (0 : ℝ), g t * Real.cos ((2 * Real.pi * ξ) * t) := by
    rw [← integral_comp_abs (f := fun t => g t * Real.cos ((2 * Real.pi * ξ) * t))]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    rcases abs_choice t with ht | ht
    · simp only [ht]
    · simp only [ht, mul_neg, Real.cos_neg]
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hpt : ∀ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • ((g |t| : ℝ) : ℂ) =
      ((g |t| * Real.cos ((2 * Real.pi * ξ) * t) : ℝ) : ℂ) -
        ((g |t| * Real.sin ((2 * Real.pi * ξ) * t) : ℝ) : ℂ) * Complex.I := by
    intro t
    have harg : -2 * Real.pi * t * ξ = -((2 * Real.pi * ξ) * t) := by ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, smul_eq_mul]
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_sub hcos.ofReal (hsin.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, hsin0, hcos2]
  simp

/-- **Sine-transform sum rule.** For `h(0) = 0` and exponentially decaying `h, h', h'', h'''`,
`ω ∫₀^∞ h(t) sin(ωt) dt` is integrable over `ω > 0` with integral `(π/2) h'(0)`. -/
theorem halfLine_sum_rule (hc : 0 < c) (d0 : ∀ t, HasDerivAt h (h1 t) t)
    (d1 : ∀ t, HasDerivAt h1 (h2 t) t) (d2 : ∀ t, HasDerivAt h2 (h3 t) t)
    (b0 : HalfLineDecay h C c) (b1 : HalfLineDecay h1 C c) (b2 : HalfLineDecay h2 C c)
    (b3 : HalfLineDecay h3 C c) (h0 : h 0 = 0) :
    IntegrableOn (fun w => w * ∫ t in Ioi (0 : ℝ), h t * Real.sin (w * t)) (Ioi 0) ∧
      ∫ w in Ioi (0 : ℝ), w * (∫ t in Ioi (0 : ℝ), h t * Real.sin (w * t)) =
        Real.pi / 2 * h1 0 := by
  set K : ℝ → ℝ := fun w => ∫ t in Ioi (0 : ℝ), h1 t * Real.cos (w * t) with hK
  have hKeq : (fun w => w * ∫ t in Ioi (0 : ℝ), h t * Real.sin (w * t)) = K := by
    funext w
    exact halfLine_sin_eq_cos hc d0 b0 b1 h0 w
  have hKb : ∀ w, |K w| ≤ (C + 2 * (C / c)) * (1 + w ^ 2)⁻¹ :=
    halfLine_cos_bound hc d1 d2 b1 b2 b3
  have hKabs : ∀ w, K |w| = K w := by
    intro w
    rcases abs_choice w with hw | hw
    · rw [hw]
    · rw [hw]
      simp only [hK, neg_mul, Real.cos_neg]
  -- the even extension of `h'`
  have hgint : Integrable fun t : ℝ => h1 |t| := halfLine_integrable_comp_abs hc b1
  have hgcont : Continuous fun t : ℝ => ((h1 |t| : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (b1.cont.comp continuous_abs)
  have hF : ∀ ξ : ℝ, 𝓕 (fun t : ℝ => ((h1 |t| : ℝ) : ℂ)) ξ = ((2 * K (2 * Real.pi * ξ) : ℝ) : ℂ) :=
    fun ξ => fourier_comp_abs hc b1 hgint ξ
  have hKcont : Continuous K := by
    have hFc : Continuous (𝓕 (fun t : ℝ => ((h1 |t| : ℝ) : ℂ))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) hgint.ofReal
    have : K = fun w => (𝓕 (fun t : ℝ => ((h1 |t| : ℝ) : ℂ)) (w / (2 * Real.pi))).re / 2 := by
      funext w
      rw [hF, Complex.ofReal_re, mul_div_cancel₀ w (by positivity : (2 * Real.pi) ≠ 0)]
      ring
    rw [this]
    exact (Complex.continuous_re.comp (hFc.comp (continuous_id.div_const _))).div_const 2
  have hKint : Integrable K :=
    Integrable.mono' (integrable_inv_one_add_sq.const_mul (C + 2 * (C / c)))
      hKcont.aestronglyMeasurable (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]; exact hKb w)
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have hFint : Integrable (𝓕 (fun t : ℝ => ((h1 |t| : ℝ) : ℂ))) := by
    have : (𝓕 (fun t : ℝ => ((h1 |t| : ℝ) : ℂ))) =
        fun ξ => ((2 * K (2 * Real.pi * ξ) : ℝ) : ℂ) := funext hF
    rw [this]
    exact ((hKint.comp_mul_left' h2pi).const_mul 2).ofReal
  have hinv := congrFun (hgcont.fourierInv_fourier_eq hgint.ofReal hFint) 0
  have hinv0 : ∫ ξ : ℝ, 𝓕 (fun t : ℝ => ((h1 |t| : ℝ) : ℂ)) ξ = ((h1 0 : ℝ) : ℂ) := by
    rw [Real.fourierInv_eq] at hinv
    simpa using hinv
  have hreal : ∫ ξ : ℝ, 2 * K (2 * Real.pi * ξ) = h1 0 := by
    simp_rw [hF] at hinv0
    rw [integral_complex_ofReal] at hinv0
    exact_mod_cast hinv0
  rw [integral_const_mul, Measure.integral_comp_mul_left K (2 * Real.pi), smul_eq_mul,
    abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)] at hreal
  have hhalf : ∫ w : ℝ, K w = 2 * ∫ w in Ioi (0 : ℝ), K w := by
    rw [← integral_comp_abs (f := K)]
    simp_rw [hKabs]
  rw [hKeq]
  refine ⟨hKint.integrableOn, ?_⟩
  rw [hhalf] at hreal
  have hpi := Real.pi_pos
  field_simp at hreal
  linarith

end SumRule

end SpikingTimeAsymmetry

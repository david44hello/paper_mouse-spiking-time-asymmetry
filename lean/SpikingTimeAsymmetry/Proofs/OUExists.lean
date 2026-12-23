-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Proofs.CrossSpectrum
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# A stationary Ornstein–Uhlenbeck process in the second-order sense exists

For all real matrices with `S0 ≻ 0`, `D ≻ 0` and `A S0 + S0 Aᵀ = -2D` there is a process on a
probability space that satisfies `IsStationaryOU`.

Choose `B` with `B Bᵀ = 2D` and put `F_{t,i}(u, k) = (exp((t-u)A) B)ᵢₖ` for `u ≤ t` and `0` for `u > t`,
square integrable functions on `ℝ × n` with Lebesgue measure times counting measure. Their inner
products are `∫ F_{t,i} F_{s,j} = (exp((t-s)A) S0)ᵢⱼ` for `s ≤ t`, because
`∫₀^∞ exp(vA) 2D exp(vAᵀ) dv = S0`. A change of density turns the measure into a probability measure and
an independent fair sign makes every mean zero, without changing the inner products.
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix MeasureTheory Filter Topology Set

/-- The fair sign: `±1` with probability `1/2` each. -/
theorem ouExists_sign : ∃ (β : Measure Bool) (_ : IsProbabilityMeasure β),
    ∫ b, (if b then (1 : ℝ) else -1) ∂β = 0 := by
  refine ⟨(2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false), ⟨?_⟩, ?_⟩
  · simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  · rw [integral_smul_measure, integral_add_measure .of_finite .of_finite, integral_dirac,
      integral_dirac]
    simp

/-- Square integrable functions on a nonzero σ-finite measure space become mean-zero square
integrable functions on a probability space with the same inner products. -/
theorem ouExists_transfer {E T : Type*} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [NeZero ν] (F : T → E → ℝ) (hF : ∀ a, MemLp (F a) 2 ν) :
    ∃ (μ : Measure (E × Bool)) (_ : IsProbabilityMeasure μ) (G : T → E × Bool → ℝ),
      (∀ a, MemLp (G a) 2 μ) ∧ (∀ a, ∫ w, G a w ∂μ = 0) ∧
        ∀ a b, ∫ w, G a w * G b w ∂μ = ∫ x, F a x * F b x ∂ν := by
  obtain ⟨β, hβ, hβ0⟩ := ouExists_sign
  set μ0 := ν.toFinite with hμ0
  set ρ := ν.rnDeriv μ0 with hρ
  have hρm : Measurable ρ := Measure.measurable_rnDeriv _ _
  have hρt : ∀ᵐ x ∂μ0, ρ x < ⊤ := Measure.rnDeriv_lt_top _ _
  have hν : μ0.withDensity ρ = ν := Measure.withDensity_rnDeriv_eq _ _ (absolutelyContinuous_toFinite ν)
  set g : E → ℝ := fun x => Real.sqrt (ρ x).toReal with hg
  have hgm : Measurable g := hρm.ennreal_toReal.sqrt
  have hgg : ∀ x, g x * g x = (ρ x).toReal := fun x => Real.mul_self_sqrt ENNReal.toReal_nonneg
  have hFm : ∀ a, AEStronglyMeasurable (F a) μ0 := fun a =>
    (hF a).aestronglyMeasurable.mono_ac (toFinite_absolutelyContinuous ν)
  have hinner : ∀ a b, ∫ x, (g x * F a x) * (g x * F b x) ∂μ0 = ∫ x, F a x * F b x ∂ν := fun a b => by
    conv_rhs => rw [← hν]
    rw [integral_withDensity_eq_integral_toReal_smul hρm hρt]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, ← hgg]
    ring
  have hsq : ∀ a, Integrable (fun x => (g x * F a x) ^ 2) μ0 := fun a => by
    have h1 : Integrable (fun x => F a x ^ 2) (μ0.withDensity ρ) := by
      rw [hν]
      exact (hF a).integrable_sq
    refine ((integrable_withDensity_iff_integrable_smul' hρm hρt).mp h1).congr
      (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, ← hgg]
    ring
  set s : Bool → ℝ := fun b => if b then 1 else -1 with hs
  have hss : ∀ b, s b * s b = 1 := fun b => by cases b <;> simp [hs]
  refine ⟨μ0.prod β, inferInstance, fun a w => (g w.1 * F a w.1) * s w.2, fun a => ?_, fun a => ?_,
    fun a b => ?_⟩
  · have hm : AEStronglyMeasurable (fun w : E × Bool => (g w.1 * F a w.1) * s w.2) (μ0.prod β) :=
      (hgm.aestronglyMeasurable.mul (hFm a)).comp_fst.mul
        (measurable_of_finite s).aestronglyMeasurable.comp_snd
    rw [memLp_two_iff_integrable_sq hm]
    refine ((hsq a).mul_prod (integrable_const (1 : ℝ) (μ := β))).congr
      (Eventually.of_forall fun w => ?_)
    simp only [mul_pow, sq (s w.2), hss]
  · rw [integral_prod_mul (fun x => g x * F a x) s, hβ0, mul_zero]
  · have h1 : ∀ w : E × Bool, (g w.1 * F a w.1) * s w.2 * ((g w.1 * F b w.1) * s w.2) =
        ((g w.1 * F a w.1) * (g w.1 * F b w.1)) * (fun _ : Bool => (1 : ℝ)) w.2 := fun w => by
      have := hss w.2
      linear_combination (g w.1 * F a w.1) * (g w.1 * F b w.1) * this
    simp_rw [h1]
    rw [integral_prod_mul (fun x => (g x * F a x) * (g x * F b x)) (fun _ : Bool => (1 : ℝ)), hinner]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]

section Kernel

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entries of `exp(vA) M exp(vAᵀ)` are continuous and decay exponentially. -/
theorem ouExists_sandwich_decay {A : Matrix n n ℝ} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hA : ∀ t, 0 ≤ t → ∀ i j, |NormedSpace.exp (t • A) i j| ≤ C * Real.exp (-c * t))
    (M : Matrix n n ℝ) (i j : n) :
    ∃ K : ℝ, HalfLineDecay (fun v : ℝ => (NormedSpace.exp (v • A) * M *
      NormedSpace.exp (v • Aᵀ)) i j) K c := by
  obtain ⟨B, hB, hb⟩ := ou_sandwich_decay hC hA 1 M
  refine ⟨∑ _q : n, B * C, continuous_iff_continuousAt.mpr fun v =>
    (ou_hasDerivAt_sandwich A M i j v).continuousAt, fun v hv => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  have h1 := hb v hv i q
  rw [Matrix.one_mul] at h1
  have h2 := hA v hv j q
  have hET : NormedSpace.exp (v • Aᵀ) q j = NormedSpace.exp (v • A) j q := by
    rw [← transpose_smul, exp_transpose, transpose_apply]
  have h3 : Real.exp (-c * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h4 := Real.exp_pos (-c * v)
  rw [abs_mul, hET]
  calc |(NormedSpace.exp (v • A) * M) i q| * |NormedSpace.exp (v • A) j q|
      ≤ (B * Real.exp (-c * v)) * (C * Real.exp (-c * v)) := by gcongr
    _ = B * C * Real.exp (-c * v) * Real.exp (-c * v) := by ring
    _ ≤ B * C * Real.exp (-c * v) * 1 := by gcongr
    _ = B * C * Real.exp (-c * v) := mul_one _

/-- `∫₀^∞ exp(vA) 2D exp(vAᵀ) dv = S0`, entry by entry. -/
theorem ouExists_gramian (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) (i j : n) :
    IntegrableOn (fun v : ℝ => (NormedSpace.exp (v • A) * ((2 : ℝ) • D) *
        NormedSpace.exp (v • Aᵀ)) i j) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), (NormedSpace.exp (v • A) * ((2 : ℝ) • D) *
        NormedSpace.exp (v • Aᵀ)) i j = S0 i j := by
  obtain ⟨C, c, hC, hc, hA⟩ := ou_exp_decay A D S0 hS0 hD hLyap
  obtain ⟨K, hK⟩ := ouExists_sandwich_decay hC hc hA ((2 : ℝ) • D) i j
  obtain ⟨L, hL⟩ := ouExists_sandwich_decay hC hc hA S0 i j
  have hint : IntegrableOn (fun v : ℝ => (NormedSpace.exp (v • A) * ((2 : ℝ) • D) *
      NormedSpace.exp (v • Aᵀ)) i j) (Ioi 0) := by
    simpa using hK.integrableOn_mul hc (k := fun _ => 1) continuous_const (fun _ => by simp)
  have hlim : Tendsto (fun v : ℝ => (NormedSpace.exp (v • A) * S0 *
      NormedSpace.exp (v • Aᵀ)) i j) atTop (𝓝 0) := by
    simpa using hL.tendsto_mul hc (k := fun _ => 1) (fun _ => by simp)
  have hd : ∀ v ∈ Ici (0 : ℝ), HasDerivAt (fun v : ℝ => (NormedSpace.exp (v • A) * S0 *
      NormedSpace.exp (v • Aᵀ)) i j) (-(NormedSpace.exp (v • A) * ((2 : ℝ) • D) *
        NormedSpace.exp (v • Aᵀ)) i j) v := fun v _ => by
    have h := ou_hasDerivAt_sandwich A S0 i j v
    rw [hLyap] at h
    simpa only [neg_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply] using h
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint.neg hlim
  rw [integral_neg] at h
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one, zero_sub] at h
  exact ⟨hint, neg_injective h⟩

open scoped MatrixOrder in
/-- A positive definite matrix `D` has a factor `B` with `B Bᵀ = 2D`. -/
theorem ouExists_factor (D : Matrix n n ℝ) (hD : D.PosDef) :
    ∃ B : Matrix n n ℝ, B * Bᵀ = (2 : ℝ) • D := by
  have h2 : ((2 : ℝ) • D).PosSemidef := (hD.smul (by norm_num : (0 : ℝ) < 2)).posSemidef
  have hT : (CFC.sqrt ((2 : ℝ) • D))ᵀ = CFC.sqrt ((2 : ℝ) • D) := by
    have h := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ((2 : ℝ) • D))).isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  exact ⟨CFC.sqrt ((2 : ℝ) • D), by
    rw [hT]; exact CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr h2)⟩

/-- The functions `F_{t,i}(u, k) = (exp((t-u)A) B)ᵢₖ` for `u ≤ t`, and `0` for `u > t`. -/
noncomputable def ouKernel (A B : Matrix n n ℝ) (a : ℝ × n) (x : ℝ × n) : ℝ :=
  if x.1 ≤ a.1 then (NormedSpace.exp ((a.1 - x.1) • A) * B) a.2 x.2 else 0

/-- For fixed `k` the product `F_{t,i}(u, k) F_{s,j}(u, k)`, `s ≤ t`, is the function
`v ↦ (exp((t-s+v)A) B)ᵢₖ (exp(vA) B)ⱼₖ` on `v ≥ 0`, evaluated at `v = s - u`. -/
theorem ouKernel_mul (A B : Matrix n n ℝ) {t s : ℝ} (hst : s ≤ t) (i j k : n) (u : ℝ) :
    ouKernel A B (t, i) (u, k) * ouKernel A B (s, j) (u, k) =
      (Ici (0 : ℝ)).indicator (fun v => (NormedSpace.exp ((t - s + v) • A) * B) i k *
        (NormedSpace.exp (v • A) * B) j k) (s - u) := by
  unfold ouKernel
  by_cases h : u ≤ s
  · have h1 : (0 : ℝ) ≤ s - u := by linarith
    rw [indicator_of_mem (mem_Ici.mpr h1), ite_eq_left (h.trans hst), ite_eq_left h,
      sub_add_sub_cancel]
  · have h1 : ¬ (0 : ℝ) ≤ s - u := by linarith
    rw [indicator_of_notMem (by simpa using h1), ite_eq_right h, mul_zero]

/-- The function of `ouKernel_mul` is integrable over `v ≥ 0`. -/
theorem ouExists_line_integrable (A D S0 B : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) {r : ℝ} (hr : 0 ≤ r) (i j k : n) :
    IntegrableOn (fun v : ℝ => (NormedSpace.exp ((r + v) • A) * B) i k *
      (NormedSpace.exp (v • A) * B) j k) (Ici 0) := by
  obtain ⟨C, c, hC, hc, hA⟩ := ou_exp_decay A D S0 hS0 hD hLyap
  obtain ⟨K, hK, hb⟩ := ou_sandwich_decay hC hA 1 B
  have hcont : ∀ i, Continuous fun v : ℝ => (NormedSpace.exp (v • A) * B) i k := fun i => by
    simpa using ou_continuous_entry 1 A B i k
  have hdecay : HalfLineDecay (fun v : ℝ => (NormedSpace.exp ((r + v) • A) * B) i k *
      (NormedSpace.exp (v • A) * B) j k) (K * K) c := by
    refine ⟨((hcont i).comp (continuous_const.add continuous_id)).mul (hcont j), fun v hv => ?_⟩
    have h1 := hb (r + v) (by linarith) i k
    have h2 := hb v hv j k
    rw [Matrix.one_mul] at h1 h2
    have h3 : Real.exp (-c * (r + v)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h4 : |(NormedSpace.exp ((r + v) • A) * B) i k| ≤ K := h1.trans (by nlinarith)
    rw [abs_mul]
    calc |(NormedSpace.exp ((r + v) • A) * B) i k| * |(NormedSpace.exp (v • A) * B) j k|
        ≤ K * (K * Real.exp (-c * v)) := by gcongr
      _ = K * K * Real.exp (-c * v) := by ring
  refine Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi ?_
  simpa using hdecay.integrableOn_mul hc (k := fun _ => 1) continuous_const (fun _ => by simp)

section Product

variable [MeasurableSpace n] [MeasurableSingletonClass n]

/-- The functions `F_{t,i}` are measurable. -/
theorem ouKernel_measurable (A B : Matrix n n ℝ) (a : ℝ × n) : Measurable (ouKernel A B a) := by
  refine measurable_from_prod_countable_left fun k => ?_
  have hcont : Continuous fun u : ℝ => (NormedSpace.exp ((a.1 - u) • A) * B) a.2 k := by
    have h := (ou_continuous_entry 1 A B a.2 k).comp ((continuous_const (y := a.1)).sub continuous_id)
    simpa [Function.comp_def] using h
  exact Measurable.ite measurableSet_Iic hcont.measurable measurable_const

/-- Products of the functions `F_{t,i}` are integrable. -/
theorem ouExists_kernel_integrable (A D S0 B : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) {t s : ℝ} (hst : s ≤ t) (i j : n) :
    Integrable (fun x => ouKernel A B (t, i) x * ouKernel A B (s, j) x)
      ((volume : Measure ℝ).prod Measure.count) := by
  refine (integrable_prod_iff' ((ouKernel_measurable A B _).mul
    (ouKernel_measurable A B _)).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun k => ?_, .of_finite⟩
  change Integrable (fun u : ℝ => ouKernel A B (t, i) (u, k) * ouKernel A B (s, j) (u, k)) volume
  simp_rw [ouKernel_mul A B hst]
  exact ((integrable_indicator_iff measurableSet_Ici).mpr
    (ouExists_line_integrable A D S0 B hS0 hD hLyap (sub_nonneg.mpr hst) i j k)).comp_sub_left s

/-- The functions `F_{t,i}` are square integrable. -/
theorem ouExists_kernel_memLp (A D S0 B : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) (a : ℝ × n) :
    MemLp (ouKernel A B a) 2 ((volume : Measure ℝ).prod Measure.count) := by
  rw [memLp_two_iff_integrable_sq (ouKernel_measurable A B a).aestronglyMeasurable]
  simpa only [sq] using ouExists_kernel_integrable A D S0 B hS0 hD hLyap (le_refl a.1) a.2 a.2

/-- Inner products of the functions `F_{t,i}`. -/
theorem ouExists_kernel_inner (A D S0 B : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) (hB : B * Bᵀ = (2 : ℝ) • D) {t s : ℝ} (hst : s ≤ t)
    (i j : n) :
    ∫ x, ouKernel A B (t, i) x * ouKernel A B (s, j) x ∂((volume : Measure ℝ).prod Measure.count) =
      (NormedSpace.exp ((t - s) • A) * S0) i j := by
  rw [integral_prod_symm _ (ouExists_kernel_integrable A D S0 B hS0 hD hLyap hst i j),
    integral_fintype .of_finite]
  simp_rw [ouKernel_mul A B hst]
  have hk : ∀ k : n, ∫ u : ℝ, (Ici (0 : ℝ)).indicator (fun v =>
      (NormedSpace.exp ((t - s + v) • A) * B) i k * (NormedSpace.exp (v • A) * B) j k) (s - u) =
      ∫ v in Ioi (0 : ℝ), (NormedSpace.exp ((t - s + v) • A) * B) i k *
        (NormedSpace.exp (v • A) * B) j k := fun k => by
    rw [integral_sub_left_eq_self (fun u => (Ici (0 : ℝ)).indicator (fun v =>
      (NormedSpace.exp ((t - s + v) • A) * B) i k * (NormedSpace.exp (v • A) * B) j k) u) volume s,
      integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  simp only [hk, measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [← integral_finsetSum _ fun k _ =>
    (ouExists_line_integrable A D S0 B hS0 hD hLyap (sub_nonneg.mpr hst) i j k).mono_set
      Ioi_subset_Ici_self]
  have hpt : ∀ v : ℝ, ∑ k, (NormedSpace.exp ((t - s + v) • A) * B) i k *
      (NormedSpace.exp (v • A) * B) j k =
      ∑ l, NormedSpace.exp ((t - s) • A) i l * (NormedSpace.exp (v • A) * ((2 : ℝ) • D) *
        NormedSpace.exp (v • Aᵀ)) l j := fun v => by
    have hadd : NormedSpace.exp ((t - s + v) • A) =
        NormedSpace.exp ((t - s) • A) * NormedSpace.exp (v • A) := by
      rw [add_smul, Matrix.exp_add_of_commute]
      exact ((Commute.refl A).smul_left _).smul_right _
    have hET : NormedSpace.exp (v • Aᵀ) = (NormedSpace.exp (v • A))ᵀ := by
      rw [← transpose_smul, exp_transpose]
    calc ∑ k, (NormedSpace.exp ((t - s + v) • A) * B) i k * (NormedSpace.exp (v • A) * B) j k
        = ((NormedSpace.exp ((t - s + v) • A) * B) * (NormedSpace.exp (v • A) * B)ᵀ) i j := by
          rw [Matrix.mul_apply]; rfl
      _ = (NormedSpace.exp ((t - s) • A) * (NormedSpace.exp (v • A) * ((2 : ℝ) • D) *
            NormedSpace.exp (v • Aᵀ))) i j := by
          rw [hadd, hET, transpose_mul, ← hB]
          simp only [Matrix.mul_assoc]
      _ = _ := Matrix.mul_apply
  simp_rw [hpt]
  rw [integral_finsetSum _ fun l _ => (ouExists_gramian A D S0 hS0 hD hLyap l j).1.const_mul _,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => by
    rw [integral_const_mul, (ouExists_gramian A D S0 hS0 hD hLyap l j).2]

end Product

/-- For all matrices with `S0 ≻ 0`, `D ≻ 0` and `A S0 + S0 Aᵀ = -2D`, some process on a probability
space satisfies `IsStationaryOU`. -/
theorem prop_3c_ou_exists_proof {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef)
    (hD : D.PosDef) (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℝ → Ω → n → ℝ), IsStationaryOU μ X A D S0 := by
  let _ : MeasurableSpace n := ⊤
  have _ : MeasurableSingletonClass n := ⟨fun _ => trivial⟩
  obtain ⟨B, hB⟩ := ouExists_factor D hD
  have hne : NeZero ((volume : Measure ℝ).prod (Measure.count : Measure n)) := ⟨by
    intro h
    have h1 : ((volume : Measure ℝ).prod (Measure.count : Measure n)) (univ ×ˢ univ) = 0 := by
      rw [h]
      rfl
    rw [Measure.prod_prod, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · simp at h1
    · exact Measure.measure_univ_ne_zero.mpr (NeZero.ne _) h1⟩
  obtain ⟨μ, hμ, G, hG2, hG0, hGG⟩ := ouExists_transfer ((volume : Measure ℝ).prod Measure.count)
    (ouKernel A B) (ouExists_kernel_memLp A D S0 B hS0 hD hLyap)
  set X : ℝ → (ℝ × n) × Bool → n → ℝ := fun t w i => G (t, i) w with hX
  have hle : ∀ t s, s ≤ t → secondMoment μ X t s = NormedSpace.exp ((t - s) • A) * S0 :=
    fun t s hst => by
      ext i j
      simp only [secondMoment, Matrix.of_apply, hX]
      rw [hGG, ouExists_kernel_inner A D S0 B hS0 hD hLyap hB hst]
  have hge : ∀ t s, t ≤ s → secondMoment μ X t s = (NormedSpace.exp ((s - t) • A) * S0)ᵀ :=
    fun t s hst => by rw [← hle s t hst, secondMoment_transpose]
  refine ⟨(ℝ × n) × Bool, inferInstance, μ, hμ, X, ?_⟩
  refine { memLp := fun t i => hG2 (t, i), mean_zero := fun t i => hG0 (t, i), shift := ?_,
           cov_eq := ?_, lyapunov := hLyap, increment := ?_ }
  · intro t s h
    rcases le_total s t with hst | hst
    · rw [hle t s hst, hle _ _ (by linarith), add_sub_add_right_eq_sub]
    · rw [hge t s hst, hge _ _ (by linarith), add_sub_add_right_eq_sub]
  · rw [hle 0 0 le_rfl]
    simp
  · intro s τ hτ i j
    have hprod : ∀ t r k l, Integrable (fun w => X t w k * X r w l) μ := fun t r k l =>
      (hG2 (t, k)).integrable_mul (hG2 (r, l))
    have hexpand : ∀ w, (X (s + τ) w i - (NormedSpace.exp (τ • A) *ᵥ X s w) i) * X s w j =
        X (s + τ) w i * X s w j - ∑ k, NormedSpace.exp (τ • A) i k * (X s w k * X s w j) := fun w => by
      rw [sub_mul, mulVec, dotProduct, Finset.sum_mul]
      simp only [mul_assoc]
    simp_rw [hexpand]
    rw [integral_sub (hprod _ _ _ _) (integrable_finsetSum _ fun k _ => (hprod _ _ _ _).const_mul _),
      integral_finsetSum _ fun k _ => (hprod _ _ _ _).const_mul _]
    simp only [integral_const_mul]
    have h1 := congrFun (congrFun (hle (s + τ) s (by linarith)) i) j
    have h2 : ∀ k, ∫ w, X s w k * X s w j ∂μ = S0 k j := fun k => by
      have h := congrFun (congrFun (hle s s le_rfl) k) j
      simpa [secondMoment] using h
    simp only [secondMoment, Matrix.of_apply, add_sub_cancel_left, Matrix.mul_apply] at h1
    simp only [h1, h2, sub_self]

end Kernel

end SpikingTimeAsymmetry

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Proofs.OrnsteinUhlenbeck
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Exponential decay of the Ornstein–Uhlenbeck propagator

If `S0 ≻ 0`, `D ≻ 0` and `A S0 + S0 Aᵀ = -2D`, then every entry of `exp(tA)` is at most `C e^{-ct}` in
absolute value for `t ≥ 0`, with some `c > 0`. So stability of the drift follows from the
Lyapunov equation.

For fixed `j` the function `φ(t) = (exp(tA) S0 exp(tAᵀ))ⱼⱼ` has derivative `-2 (exp(tA) D exp(tAᵀ))ⱼⱼ`.
Since `D ⪰ c S0` for some `c > 0`, `φ(t) e^{2ct}` is nonincreasing, and `S0 ⪰ σ I` turns the bound on
`φ` into a bound on row `j` of `exp(tA)`.
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix Filter Topology

section Decay

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A positive definite form is bounded below by a positive multiple of the squared length. -/
theorem ou_posDef_lower {M : Matrix n n ℝ} (hM : M.PosDef) :
    ∃ a : ℝ, 0 < a ∧ ∀ v : n → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, one_pos, fun v => by simp [dotProduct]⟩
  let q : (n → ℝ) → ℝ := fun v => v ⬝ᵥ (M *ᵥ v)
  have hq : Continuous q := by
    unfold q
    exact Continuous.dotProduct continuous_id (Continuous.matrix_mulVec continuous_const
      continuous_id)
  let K : Set (n → ℝ) := {v | v ⬝ᵥ v = 1}
  have hKclosed : IsClosed K :=
    isClosed_eq (Continuous.dotProduct continuous_id continuous_id) continuous_const
  have hKbdd : K ⊆ Set.Icc (fun _ => -1) (fun _ => 1) := by
    intro v hv
    have hv1 : ∑ i, v i * v i = 1 := hv
    have hi : ∀ i, v i ^ 2 ≤ 1 := by
      intro i
      calc v i ^ 2 = v i * v i := sq _
        _ ≤ ∑ i, v i * v i :=
          Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
            (Finset.mem_univ i)
        _ = 1 := hv1
    exact ⟨fun i => (abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (hi i))).1,
      fun i => (abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (hi i))).2⟩
  have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset hKclosed hKbdd
  have hKne : K.Nonempty := by
    obtain ⟨i⟩ := hn
    exact ⟨Pi.single i 1, by simp [K]⟩
  obtain ⟨u, huK, hu⟩ := hKc.exists_isMinOn hKne hq.continuousOn
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [K] at huK
  have hpos : 0 < q u := by
    have := hM.dotProduct_mulVec_pos hu0
    simpa [q] using this
  refine ⟨q u, hpos, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hvv : 0 < v ⬝ᵥ v := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => hv ?_
    exact dotProduct_self_eq_zero.mp h.symm
  set r := Real.sqrt (v ⬝ᵥ v) with hr
  have hrpos : 0 < r := Real.sqrt_pos.mpr hvv
  have hr2 : r * r = v ⬝ᵥ v := Real.mul_self_sqrt hvv.le
  have hmem : r⁻¹ • v ∈ K := by
    change (r⁻¹ • v) ⬝ᵥ (r⁻¹ • v) = 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hr2]
    field_simp
  have hle : q u ≤ q (r⁻¹ • v) := hu hmem
  have hq2 : q (r⁻¹ • v) = r⁻¹ * (r⁻¹ * (v ⬝ᵥ (M *ᵥ v))) := by
    simp only [q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hq2] at hle
  calc q u * (v ⬝ᵥ v) = q u * (r * r) := by rw [hr2]
    _ ≤ (r⁻¹ * (r⁻¹ * (v ⬝ᵥ (M *ᵥ v)))) * (r * r) := by gcongr
    _ = v ⬝ᵥ (M *ᵥ v) := by field_simp

omit [DecidableEq n] in
/-- Every quadratic form is bounded above by a positive multiple of the squared length. -/
theorem ou_form_upper (M : Matrix n n ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ v : n → ℝ, v ⬝ᵥ (M *ᵥ v) ≤ b * (v ⬝ᵥ v) := by
  refine ⟨(∑ i, ∑ j, |M i j|) + 1, by positivity, fun v => ?_⟩
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hsq : ∀ i, v i ^ 2 ≤ v ⬝ᵥ v := fun i => by
    rw [sq]
    exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have h1 : v ⬝ᵥ (M *ᵥ v) ≤ (∑ i, ∑ j, |M i j|) * (v ⬝ᵥ v) := by
    have hexp : v ⬝ᵥ (M *ᵥ v) = ∑ i, ∑ j, M i j * (v i * v j) := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 : |v i * v j| ≤ v ⬝ᵥ v := by
      have h3 := two_mul_le_add_sq |v i| |v j|
      have h4 := hsq i
      have h5 := hsq j
      rw [sq_abs, sq_abs] at h3
      rw [abs_mul]
      linarith
    calc M i j * (v i * v j) ≤ |M i j * (v i * v j)| := le_abs_self _
      _ = |M i j| * |v i * v j| := abs_mul _ _
      _ ≤ |M i j| * (v ⬝ᵥ v) := by gcongr
  linarith

/-- Entrywise derivative of `t ↦ M exp(tA) N`. -/
theorem ou_hasDerivAt_entry (M A N : Matrix n n ℝ) (i j : n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (M * NormedSpace.exp (t • A) * N) i j)
      ((M * A * NormedSpace.exp (t • A) * N) i j) t := by
  open scoped Matrix.Norms.Operator in
  have h1 : HasDerivAt (fun t : ℝ => M * NormedSpace.exp (t • A) * N)
      (M * (A * NormedSpace.exp (t • A)) * N) t :=
    ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).const_mul M).mul_const N
  have h2 := hasDerivAt_pi.mp (hasDerivAt_pi.mp h1 i) j
  simpa only [Matrix.mul_assoc] using h2

/-- Entrywise derivative of `t ↦ exp(tA) S0 exp(tAᵀ)`. -/
theorem ou_hasDerivAt_sandwich (A S0 : Matrix n n ℝ) (i j : n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A) * S0 * NormedSpace.exp (t • Aᵀ)) i j)
      ((NormedSpace.exp (t • A) * (A * S0 + S0 * Aᵀ) * NormedSpace.exp (t • Aᵀ)) i j) t := by
  open scoped Matrix.Norms.Operator in
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) * S0 * NormedSpace.exp (t • Aᵀ))
      (NormedSpace.exp (t • A) * A * S0 * NormedSpace.exp (t • Aᵀ) +
        NormedSpace.exp (t • A) * S0 * (Aᵀ * NormedSpace.exp (t • Aᵀ))) t :=
    ((hasDerivAt_exp_smul_const (𝕂 := ℝ) A t).mul_const S0).mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Aᵀ t)
  have h2 := hasDerivAt_pi.mp (hasDerivAt_pi.mp h1 i) j
  convert h2 using 1
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- The diagonal entry of `E M Eᵀ` is the quadratic form of `M` at row `j` of `E`. -/
theorem ou_sandwich_diag (E M : Matrix n n ℝ) (j : n) :
    (E * M * Eᵀ) j j = E j ⬝ᵥ (M *ᵥ E j) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [dotProduct, Matrix.mul_apply, mulVec, transpose_apply]

/-- **Stability from the Lyapunov equation.** If `S0 ≻ 0`, `D ≻ 0` and `A S0 + S0 Aᵀ = -2D`, the
entries of `exp(tA)` decay exponentially for `t ≥ 0`. -/
theorem ou_exp_decay (A D S0 : Matrix n n ℝ) (hS0 : S0.PosDef) (hD : D.PosDef)
    (hLyap : A * S0 + S0 * Aᵀ = -(2 : ℝ) • D) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ t, 0 ≤ t → ∀ i j,
      |NormedSpace.exp (t • A) i j| ≤ C * Real.exp (-c * t) := by
  obtain ⟨a, ha, hDlow⟩ := ou_posDef_lower hD
  obtain ⟨s, hs, hSlow⟩ := ou_posDef_lower hS0
  obtain ⟨b, hb, hSup⟩ := ou_form_upper S0
  set c := a / b with hcdef
  have hc : 0 < c := div_pos ha hb
  have hDS : ∀ v : n → ℝ, c * (v ⬝ᵥ (S0 *ᵥ v)) ≤ v ⬝ᵥ (D *ᵥ v) := fun v => by
    calc c * (v ⬝ᵥ (S0 *ᵥ v)) ≤ c * (b * (v ⬝ᵥ v)) := by gcongr; exact hSup v
      _ = a * (v ⬝ᵥ v) := by rw [hcdef]; field_simp
      _ ≤ v ⬝ᵥ (D *ᵥ v) := hDlow v
  have hET : ∀ t : ℝ, NormedSpace.exp (t • Aᵀ) = (NormedSpace.exp (t • A))ᵀ := fun t => by
    rw [← transpose_smul, exp_transpose]
  set φ : n → ℝ → ℝ := fun j t =>
    (NormedSpace.exp (t • A) * S0 * NormedSpace.exp (t • Aᵀ)) j j with hφ
  have hφform : ∀ j t, φ j t =
      NormedSpace.exp (t • A) j ⬝ᵥ (S0 *ᵥ NormedSpace.exp (t • A) j) := fun j t => by
    simp only [hφ, hET, ou_sandwich_diag]
  have hφd : ∀ j t, HasDerivAt (φ j)
      (-2 * (NormedSpace.exp (t • A) j ⬝ᵥ (D *ᵥ NormedSpace.exp (t • A) j))) t := fun j t => by
    have h := ou_hasDerivAt_sandwich A S0 j j t
    rw [hLyap, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, hET, ou_sandwich_diag,
      smul_eq_mul] at h
    exact h
  have hanti : ∀ j, Antitone fun t => φ j t * Real.exp (2 * c * t) := fun j => by
    have hd : ∀ t, HasDerivAt (fun t => φ j t * Real.exp (2 * c * t))
        (-2 * (NormedSpace.exp (t • A) j ⬝ᵥ (D *ᵥ NormedSpace.exp (t • A) j)) *
          Real.exp (2 * c * t) + φ j t * (Real.exp (2 * c * t) * (2 * c))) t := fun t => by
      have he : HasDerivAt (fun t : ℝ => Real.exp (2 * c * t))
          (Real.exp (2 * c * t) * (2 * c)) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * c)).exp
      exact (hφd j t).mul he
    refine antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) fun t => ?_
    rw [(hd t).deriv]
    have h1 := hDS (NormedSpace.exp (t • A) j)
    rw [← hφform] at h1
    have h2 := Real.exp_pos (2 * c * t)
    nlinarith
  have hφ0 : ∀ j, 0 ≤ φ j 0 := fun j => by
    rw [hφform]
    exact le_trans (mul_nonneg hs.le (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) (hSlow _)
  refine ⟨∑ j, Real.sqrt (φ j 0 / s), c, Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _, hc,
    fun t ht i j => ?_⟩
  have h1 : φ i t * Real.exp (2 * c * t) ≤ φ i 0 := by simpa using hanti i ht
  have h2 : φ i t ≤ φ i 0 * Real.exp (-(2 * c * t)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h1
  have h3 : s * (NormedSpace.exp (t • A) i j) ^ 2 ≤ φ i t := by
    rw [hφform]
    refine le_trans ?_ (hSlow _)
    gcongr
    rw [sq]
    exact Finset.single_le_sum (f := fun k => NormedSpace.exp (t • A) i k *
      NormedSpace.exp (t • A) i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
  have h4 : (NormedSpace.exp (t • A) i j) ^ 2 ≤ φ i 0 / s * (Real.exp (-c * t)) ^ 2 := by
    have h5 : (Real.exp (-c * t)) ^ 2 = Real.exp (-(2 * c * t)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h5, div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith
  have h6 : |NormedSpace.exp (t • A) i j| ≤ Real.sqrt (φ i 0 / s) * Real.exp (-c * t) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hφ0 i) hs.le)]
    exact h4
  refine h6.trans ?_
  gcongr
  exact Finset.single_le_sum (f := fun j => Real.sqrt (φ j 0 / s))
    (fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ i)

/-- Entries of `M exp(tA) N` inherit the exponential decay. -/
theorem ou_sandwich_decay {A : Matrix n n ℝ} {C c : ℝ} (hC : 0 ≤ C)
    (hA : ∀ t, 0 ≤ t → ∀ i j, |NormedSpace.exp (t • A) i j| ≤ C * Real.exp (-c * t))
    (M N : Matrix n n ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, 0 ≤ t → ∀ i j,
      |(M * NormedSpace.exp (t • A) * N) i j| ≤ B * Real.exp (-c * t) := by
  refine ⟨∑ i, ∑ j, ∑ q, ∑ p, |M i p| * C * |N q j|, by positivity, fun t ht i j => ?_⟩
  have h1 : |(M * NormedSpace.exp (t • A) * N) i j| ≤
      (∑ q, ∑ p, |M i p| * C * |N q j|) * Real.exp (-c * t) := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul, abs_mul]
    calc |M i p| * |NormedSpace.exp (t • A) p q| * |N q j|
        ≤ |M i p| * (C * Real.exp (-c * t)) * |N q j| := by gcongr; exact hA t ht p q
      _ = |M i p| * C * |N q j| * Real.exp (-c * t) := by ring
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  calc (∑ q, ∑ p, |M i p| * C * |N q j|)
      ≤ ∑ j, ∑ q, ∑ p, |M i p| * C * |N q j| :=
        Finset.single_le_sum (f := fun j => ∑ q, ∑ p, |M i p| * C * |N q j|)
          (fun j _ => by positivity) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, ∑ q, ∑ p, |M i p| * C * |N q j| :=
        Finset.single_le_sum (f := fun i => ∑ j, ∑ q, ∑ p, |M i p| * C * |N q j|)
          (fun i _ => by positivity) (Finset.mem_univ i)

end Decay

end SpikingTimeAsymmetry

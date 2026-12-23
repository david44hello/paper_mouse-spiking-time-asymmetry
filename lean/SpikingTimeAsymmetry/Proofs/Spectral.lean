-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace SpikingTimeAsymmetry

open Finset

noncomputable section

/- The expected log rank under the spectral weights increases with the cutoff.
Its derivative in the exponent is minus the variance of log rank. -/

private def wt (i : ℕ) (a : ℝ) : ℝ := (i : ℝ) ^ (-a)
private def mass (k : ℕ) (a : ℝ) : ℝ := ∑ i ∈ Icc 1 k, wt i a
private def moment (k : ℕ) (a : ℝ) : ℝ := ∑ i ∈ Icc 1 k, wt i a * Real.log i
private def moment₂ (k : ℕ) (a : ℝ) : ℝ := ∑ i ∈ Icc 1 k, wt i a * (Real.log i) ^ 2
private def meanLog (k : ℕ) (a : ℝ) : ℝ := moment k a / mass k a

variable {k m : ℕ}

private lemma rank_pos {i : ℕ} (hi : i ∈ Icc 1 k) : (0 : ℝ) < i :=
  Nat.cast_pos.mpr (mem_Icc.mp hi).1

private lemma wt_pos {i : ℕ} (hi : i ∈ Icc 1 k) (a : ℝ) : 0 < wt i a :=
  Real.rpow_pos_of_pos (rank_pos hi) _

private lemma mass_pos (hk : 1 ≤ k) (a : ℝ) : 0 < mass k a :=
  sum_pos (fun _ hi => wt_pos hi a) ⟨1, mem_Icc.mpr ⟨le_rfl, hk⟩⟩

private lemma meanLog_succ (hk : 1 ≤ k) (a : ℝ) :
    meanLog k a < meanLog (k+1) a := by
  have hs : 1 ≤ k + 1 := Nat.succ_pos _
  have htail : moment k a < mass k a * Real.log (↑(k+1) : ℝ) := by
    unfold moment mass
    rw [sum_mul]
    refine sum_lt_sum_of_nonempty ⟨1, mem_Icc.mpr ⟨le_rfl, hk⟩⟩ fun i hi => ?_
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (rank_pos hi)
      (Nat.cast_lt.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2))) (wt_pos hi a)
  have hw := wt_pos (mem_Icc.mpr ⟨hs, le_rfl⟩) a
  apply (div_lt_div_iff₀ (mass_pos hk a) (mass_pos hs a)).mpr
  have hn : k + 1 ∉ Icc 1 k := by simp
  have hmass : mass (k+1) a = wt (k+1) a + mass k a := by
    unfold mass
    rw [← insert_Icc_right_eq_Icc_add_one hs, sum_insert hn]
  have hmom : moment (k+1) a = wt (k+1) a * Real.log (↑(k+1) : ℝ) + moment k a := by
    unfold moment
    rw [← insert_Icc_right_eq_Icc_add_one hs, sum_insert hn]
  rw [hmass, hmom]
  linarith only [mul_lt_mul_of_pos_left htail hw]

private lemma meanLog_lt (hm : 1 ≤ m) (hmk : m < k) (a : ℝ) :
    meanLog m a < meanLog k a := by
  induction k, hmk using Nat.le_induction with
  | base => exact meanLog_succ hm a
  | succ n hn ih => exact ih.trans (meanLog_succ (by omega) a)

private lemma wt_deriv {i : ℕ} (hi : i ∈ Icc 1 k) (a : ℝ) :
    HasDerivAt (wt i) (-(wt i a * Real.log i)) a := by
  unfold wt
  simpa only [Pi.neg_apply, mul_neg, mul_one, one_mul, neg_mul, mul_comm] using
    ((hasDerivAt_id' a).neg.const_rpow (rank_pos hi))

private lemma mass_deriv (k : ℕ) (a : ℝ) :
    HasDerivAt (mass k) (-moment k a) a := by
  unfold mass moment
  rw [← sum_neg_distrib]
  exact HasDerivAt.fun_sum fun _ hi => wt_deriv hi a

private lemma moment_deriv (k : ℕ) (a : ℝ) :
    HasDerivAt (moment k) (-moment₂ k a) a := by
  unfold moment moment₂
  rw [← sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i hi => ?_
  simpa only [neg_mul, mul_assoc, sq] using (wt_deriv hi a).mul_const (Real.log i)

private lemma variance_pos (hk : 2 ≤ k) (a : ℝ) :
    0 < moment₂ k a - 2 * meanLog k a * moment k a + (meanLog k a)^2 * mass k a := by
  have h₁ : 1 ∈ Icc 1 k := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h₂ : 2 ∈ Icc 1 k := mem_Icc.mpr ⟨by decide, hk⟩
  have hlog : Real.log (↑(1 : ℕ) : ℝ) < Real.log (↑(2 : ℕ) : ℝ) :=
    Real.log_lt_log (rank_pos h₁) (Nat.cast_lt.mpr (by decide))
  have hw : ∃ i ∈ Icc 1 k, Real.log (i : ℝ) ≠ meanLog k a := by
    by_cases h : Real.log (↑(1 : ℕ) : ℝ) = meanLog k a
    · exact ⟨2, h₂, (h ▸ hlog : meanLog k a < _).ne'⟩
    · exact ⟨1, h₁, h⟩
  obtain ⟨i, hi, hne⟩ := hw
  calc
    0 < ∑ j ∈ Icc 1 k, wt j a * (Real.log j - meanLog k a)^2 :=
      sum_pos' (fun j hj => mul_nonneg (wt_pos hj a).le (sq_nonneg _))
        ⟨i, hi, mul_pos (wt_pos hi a) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))⟩
    _ = _ := by
      unfold moment₂ moment mass
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring

private lemma meanLog_anti (hk : 2 ≤ k) : StrictAnti (meanLog k) := by
  apply strictAnti_of_deriv_neg
  intro a
  have hz := mass_pos (show 1 ≤ k by omega) a
  have hv := variance_pos hk a
  unfold meanLog at hv ⊢
  rw [((moment_deriv k a).fun_div (mass_deriv k a) hz.ne').deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hz)
  field_simp at hv
  linarith only [hv]

private lemma fFrac_pos (hm : 1 ≤ m) (hk : 1 ≤ k) (a : ℝ) : 0 < fFrac k m a :=
  div_pos (mass_pos hm a) (mass_pos hk a)

private lemma fFrac_deriv (hm : 1 ≤ m) (hk : 1 ≤ k) (a : ℝ) :
    HasDerivAt (fFrac k m) (fFrac k m a * (meanLog k a - meanLog m a)) a := by
  have hm' := mass_pos hm a
  have hk' := mass_pos hk a
  change HasDerivAt (fun x => mass m x / mass k x)
    (mass m a / mass k a * (meanLog k a - meanLog m a)) a
  convert (mass_deriv m a).fun_div (mass_deriv k a) hk'.ne' using 1
  unfold meanLog
  field_simp
  ring

private lemma fFrac_mono (hm : 1 ≤ m) (hmk : m < k) : StrictMono (fFrac k m) := by
  apply strictMono_of_deriv_pos
  intro a
  have hk := hm.trans hmk.le
  rw [(fFrac_deriv hm hk a).deriv]
  exact mul_pos (fFrac_pos hm hk a) (sub_pos.mpr (meanLog_lt hm hmk a))

private lemma dEff_eq (k : ℕ) : dEff k = fun x => mass k x * mass k x / mass k (x + x) := by
  funext a
  unfold dEff mass wt
  rw [sq]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [neg_add, Real.rpow_add (rank_pos hi), sq]

private lemma dEff_pos (hk : 1 ≤ k) (a : ℝ) : 0 < dEff k a := by
  rw [dEff_eq]
  exact div_pos (mul_pos (mass_pos hk a) (mass_pos hk a)) (mass_pos hk _)

private lemma ratio_deriv_id (x y p q : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x * x / y * (2 * (q / y - p / x)) =
      ((-p * x + x * -p) * y - x * x * (-q * (1+1))) / y ^ 2 := by
  field_simp
  ring

private lemma dEff_deriv (hk : 1 ≤ k) (a : ℝ) :
    HasDerivAt (dEff k) (dEff k a * (2 * (meanLog k (a + a) - meanLog k a))) a := by
  have hden : HasDerivAt (fun x => mass k (x+x)) (-moment k (a+a) * (1+1)) a :=
    (mass_deriv k (a+a)).comp (h := fun x => x+x) a ((hasDerivAt_id' a).add (hasDerivAt_id' a))
  have hbase := mass_deriv k a
  have h₁ := mass_pos hk a
  have h₂ := mass_pos hk (a+a)
  rw [dEff_eq]
  convert (hbase.fun_mul hbase).fun_div hden h₂.ne' using 1
  unfold meanLog
  exact ratio_deriv_id _ _ _ _ h₁ h₂

private lemma dEff_anti (hk : 2 ≤ k) : StrictAntiOn (dEff k) (Set.Ici 0) := by
  have hk' : 1 ≤ k := by omega
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun a _ => (dEff_deriv hk' a).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ici, Set.mem_Ioi] at ha
    rw [(dEff_deriv hk' a).deriv]
    exact mul_neg_of_pos_of_neg (dEff_pos hk' a) (mul_neg_of_pos_of_neg zero_lt_two
      (sub_neg.mpr (meanLog_anti hk (lt_add_of_pos_right a ha))))

theorem prop_3b_fFrac_strictMono_proof (K m : ℕ) (hm : 0 < m) (hmK : m < K) :
    StrictMono (fFrac K m) := by
  exact fFrac_mono hm hmK

theorem prop_3b_dEff_strictAntiOn_proof (K : ℕ) (hK : 2 ≤ K) : StrictAntiOn (dEff K) (Set.Ici 0) := by
  exact dEff_anti hK

theorem prop_3b_dEff_deriv_zero_proof (K : ℕ) : HasDerivAt (dEff K) 0 0 := by
  cases K with
  | zero =>
    have h : dEff 0 = fun _ => 0 := by
      funext x
      simp [dEff]
    rw [h]
    exact hasDerivAt_const _ _
  | succ k => simpa using dEff_deriv (Nat.succ_pos k) 0

theorem prop_3b_log_derivatives_proof (K m : ℕ) (hm : 0 < m) (hmK : m < K) (α : ℝ) :
    let meanLogRank : ℕ → ℝ → ℝ := fun N β =>
      (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β) * Real.log k) / ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-β)
    HasDerivAt (fun a => Real.log (fFrac K m a)) (meanLogRank K α - meanLogRank m α) α ∧
      0 < meanLogRank K α - meanLogRank m α ∧
      HasDerivAt (fun a => Real.log (dEff K a))
        (2 * (meanLogRank K (2 * α) - meanLogRank K α)) α ∧
      (0 < α → 2 * (meanLogRank K (2 * α) - meanLogRank K α) < 0) := by
  have hK : 1 ≤ K := by omega
  have hf := fFrac_pos hm hK α
  have hd := dEff_pos hK α
  refine ⟨?_, sub_pos.mpr (meanLog_lt hm hmK α), ?_, fun hα => ?_⟩
  · have h := (fFrac_deriv hm hK α).log hf.ne'
    rwa [mul_div_cancel_left₀ _ hf.ne'] at h
  · have h := (dEff_deriv hK α).log hd.ne'
    rwa [mul_div_cancel_left₀ _ hd.ne', ← two_mul] at h
  · exact mul_neg_of_pos_of_neg zero_lt_two
      (sub_neg.mpr (meanLog_anti (by omega) (by linarith : α < 2 * α)))

theorem prop_3b_dEff_one_proof (α : ℝ) : dEff 1 α = 1 := by
  simp [dEff, Icc_self]

end

end SpikingTimeAsymmetry

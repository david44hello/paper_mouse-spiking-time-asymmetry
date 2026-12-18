-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpikingTimeAsymmetry.Defs.Basic

/-!
# Explicit constructions used by the counterexamples

* `cyclePath` is the stationary 8-state periodic path `(e₁, 0, e₂, 0, −e₁, 0, −e₂, 0)` in `ℝ²`
  (uniform random phase), `periodicTrial ph` its 3-bin trial starting at phase `ph`.
* `trialFit b` is the fitted pair covariance of one 3-bin trial `b₀, b₁, b₂`: two lag-1
  transitions `(b₀, b₁)`, `(b₁, b₂)` (divided by 2), separate endpoint centering of the starts
  `{b₀, b₁}` and of the ends `{b₁, b₂}`, endpoint-symmetrized marginal
  `Σ̂₀ = ½(Σ̂₀₀ + Σ̂₁₁)` plus ridge `I/4`, and lag block `Σ̂₀₁`.
-/

@[expose] public section

namespace SpikingTimeAsymmetry

open Matrix

/-- The 8-state periodic path `(e₁, 0, e₂, 0, −e₁, 0, −e₂, 0)` in `ℝ²`. -/
def cyclePath : Fin 8 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 0], ![0, 1], ![0, 0], ![-1, 0], ![0, 0], ![0, -1], ![0, 0]]

/-- The state of the periodic path at time `k` (indices mod 8). -/
def cycleState (k : ℕ) : Fin 2 → ℝ := cyclePath ⟨k % 8, Nat.mod_lt _ (by norm_num)⟩

/-- The 3-bin trial `(x_ph, x_{ph+1}, x_{ph+2})` of the periodic path started at phase `ph`. -/
def periodicTrial (ph : Fin 8) : Fin 3 → Fin 2 → ℝ := fun t => cycleState (ph.val + t.val)

/-- Fitted pair covariance of one 3-bin trial with separate endpoint centering,
endpoint-symmetrized marginal and ridge `I/4`. -/
noncomputable def trialFit (b : Fin 3 → Fin 2 → ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  let u0 := b 0 - (1 / 2 : ℝ) • (b 0 + b 1)
  let u1 := b 1 - (1 / 2 : ℝ) • (b 0 + b 1)
  let v0 := b 1 - (1 / 2 : ℝ) • (b 1 + b 2)
  let v1 := b 2 - (1 / 2 : ℝ) • (b 1 + b 2)
  let S00 := (1 / 2 : ℝ) • (vecMulVec u0 u0 + vecMulVec u1 u1)
  let S11 := (1 / 2 : ℝ) • (vecMulVec v0 v0 + vecMulVec v1 v1)
  let S01 := (1 / 2 : ℝ) • (vecMulVec u0 v0 + vecMulVec u1 v1)
  gammaF ((1 / 2 : ℝ) • (S00 + S11) + (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) S01

end SpikingTimeAsymmetry

module

public import Strichartz.GaussianSchurSample
import all Strichartz.GaussianSchurSample
public import Strichartz.SchurL2
import all Strichartz.SchurL2

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The sampled Schur certificates act on arbitrary L² functions. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock.Basis GaussianMoments GaussianMoments.SchurTree

theorem even_l2_sample (i : ℕ) (hi : i ≤ 600)
    (z : ℂ) (b : LineH) (hb : ⟪standard 0,b⟫_ℂ = 0) :
    kappa*(sample i)^2*(∫ x : ℝ, coordinate x*‖(z • standard 0+b) x‖^2) ≤
      (A*lowerMass i+B)*‖z‖^2+E*lowerMass i*‖b‖^2+
      (∫ x : ℝ, evenMultiplier (coordinate x)*‖b x‖^2)+
      2*(∫ x : ℝ, correction (coordinate x)*⟪(z • standard 0) x,b x⟫_ℝ) :=
  schur_l2 (by norm_num [commonDenominator] : (0:ℝ)<1/commonDenominator)
    (sample_denominator_lower i hi) (sample_schur_bound i hi) z b hb

end Strichartz.Schmidt.Replace

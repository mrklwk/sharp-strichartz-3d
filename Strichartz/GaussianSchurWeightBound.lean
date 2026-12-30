module

public import Strichartz.GaussianSchurWeightMeaning
import all Strichartz.GaussianSchurWeightMeaning
public import Strichartz.GaussianSchurWeightChecks
import all Strichartz.GaussianSchurWeightChecks

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
namespace Strichartz.GaussianMoments.SchurTree

theorem actual_weight_upper (j : ℕ) (hj : j ≤ 512) :
    weight 512 j ≤ (weights j:ℝ)/Certificate.scale := by
  have h := upper_mass_bound j hj
  have he : (upperMass j:ℝ) = (weights j:ℝ) := by
    exact_mod_cast (weight_integer_identity j hj).symm
  rwa [he] at h

end Strichartz.GaussianMoments.SchurTree

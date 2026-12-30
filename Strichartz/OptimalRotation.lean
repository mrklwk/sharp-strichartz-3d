module

public import Strichartz.SchmidtFree
import all Strichartz.SchmidtFree
public import Strichartz.PuritySwap
import all Strichartz.PuritySwap
public import Strichartz.RotateBasic
import all Strichartz.RotateBasic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # An optimal choice of plane for each input -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free
open Lens

def purity (F : H) := ProductL2.purity (joinL2.symm F)

def OptimalPlane (F : H) : Prop := ∀ A : Rotation, purity (rotate A F) ≤ purity F

theorem plane_exists (F : H) : ∃ A : Rotation, OptimalPlane (rotate A F) := by
  have hc : Continuous (fun A : Rotation => purity (rotate A F)) :=
    (ProductL2.continuous_purity _ _).comp (joinL2.symm.continuous.comp (continuous_rotate F))
  obtain ⟨A,_,hm⟩ := isCompact_univ.exists_isMaxOn
    ⟨LinearIsometryEquiv.refl ℝ R3,Set.mem_univ _⟩ hc.continuousOn
  refine ⟨A,fun B => ?_⟩
  rw [rotate_composition]
  exact hm (Set.mem_univ (B.trans A))

theorem Decomposition.fourth {F : H} {ι : Type} (d : Decomposition F ι) :
    HasSum (fun i => d.a i ^ 4) (purity F) :=
  ProductL2.purity_sum d.plane d.line d.expansion

end Strichartz.Free

module

public import Strichartz.UniquePowers
import all Strichartz.UniquePowers
public import Strichartz.MomentumSpan
import all Strichartz.MomentumSpan

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Diagonal Gaussian tensor powers generate the collision subspaces -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussianPair_family :
    Collision.Family ((volume : Measure E).prod (volume : Measure E))
      pairMomentum (gaussianPair E) :=
  ⟨fun _ hz => gaussianPair_factored hz,fun {_} hF {_} hu => mem_gaussianPair hF hu⟩

theorem gaussianTriple_family :
    Collision.Family ((volume : Measure E).prod
      ((volume : Measure E).prod (volume : Measure E)))
      tripleMomentum (gaussianTriple E) :=
  ⟨fun _ hz => gaussianTriple_factored hz,fun {_} hF {_} hu => mem_gaussianTriple hF hu⟩

end Strichartz.Free

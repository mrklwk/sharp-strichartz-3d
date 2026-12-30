module

public import Strichartz.TripleFree
import all Strichartz.TripleFree
public import Strichartz.TripleClosed
import all Strichartz.TripleClosed
public import Strichartz.TripleRecur
import all Strichartz.TripleRecur
public import Strichartz.TripleWave
import all Strichartz.TripleWave
public import Strichartz.TripleSeries
import all Strichartz.TripleSeries

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The actual sixth-moment deficit and the three-coordinate estimate.
The line factor need only have a closest Gaussian. -/
noncomputable section
namespace Strichartz.Free.Decomposition
open Gauss Gauss.Line.Fock TripleBlock Collision
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

theorem triple_representation (hp : d.BestLine a p) :
    d.TripleRepresentation hp := by
  intro c
  rw [d.free_defect]
  refine TripleBlock.expand _ _ _ (span_project _ _ _ ?_)
  intro w hw n
  obtain ⟨C,A,B,he⟩ := line_wave hp.1.2.1 c hw
  obtain ⟨u,v,hr⟩ := line_recurrence hp.1.2.1 c w C A B he
  exact recur_span _ u v hr n

theorem triple_bound (hp : d.BestLine a p) : d.TripleBound p :=
  d.triple_of_representation hp (d.triple_representation hp)

theorem sixth_of_overlap (hp : d.BestLine a p) (hl : d.gap₆ < 13/125)
    (hm : 2/5 ≤ 1-d.miss p) :
    d.miss p < 39/250 ∧ 2*d.miss p/3 ≤ d.gap₆ :=
  d.sixth_estimate hp hl ⟨hm,d.triple_bound hp⟩

end Strichartz.Free.Decomposition

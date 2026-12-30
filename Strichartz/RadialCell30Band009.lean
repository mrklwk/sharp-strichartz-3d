module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch007
import all Strichartz.RadialCell30Batch007

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band009 : CellBand := ⟨(127/500),(129/500),[
⟨(0/1),(41/100),cell0072⟩,
⟨(41/100),(23/50),cell0073⟩,
⟨(23/50),(1/2),cell0074⟩,
⟨(1/2),(11/20),cell0075⟩,
⟨(11/20),(3/5),cell0076⟩,
⟨(3/5),(17/25),cell0077⟩,
⟨(17/25),(4/5),cell0078⟩,
⟨(4/5),(1/1),cell0079⟩]⟩
theorem band009_valid : ∀c∈band009.value,c.value.Valid := by
  simp only [band009, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0072_valid,cell0073_valid,cell0074_valid,cell0075_valid,cell0076_valid,cell0077_valid,cell0078_valid,cell0079_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

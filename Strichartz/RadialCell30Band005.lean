module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch004
import all Strichartz.RadialCell30Batch004

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band005 : CellBand := ⟨(119/500),(121/500),[
⟨(0/1),(41/100),cell0040⟩,
⟨(41/100),(23/50),cell0041⟩,
⟨(23/50),(1/2),cell0042⟩,
⟨(1/2),(11/20),cell0043⟩,
⟨(11/20),(3/5),cell0044⟩,
⟨(3/5),(17/25),cell0045⟩,
⟨(17/25),(4/5),cell0046⟩,
⟨(4/5),(1/1),cell0047⟩]⟩
theorem band005_valid : ∀c∈band005.value,c.value.Valid := by
  simp only [band005, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0040_valid,cell0041_valid,cell0042_valid,cell0043_valid,cell0044_valid,cell0045_valid,cell0046_valid,cell0047_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

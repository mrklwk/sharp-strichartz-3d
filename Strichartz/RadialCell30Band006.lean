module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch004
import all Strichartz.RadialCell30Batch004
public import Strichartz.RadialCell30Batch005
import all Strichartz.RadialCell30Batch005

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band006 : CellBand := ⟨(121/500),(123/500),[
⟨(0/1),(41/100),cell0048⟩,
⟨(41/100),(23/50),cell0049⟩,
⟨(23/50),(1/2),cell0050⟩,
⟨(1/2),(11/20),cell0051⟩,
⟨(11/20),(3/5),cell0052⟩,
⟨(3/5),(17/25),cell0053⟩,
⟨(17/25),(4/5),cell0054⟩,
⟨(4/5),(1/1),cell0055⟩]⟩
theorem band006_valid : ∀c∈band006.value,c.value.Valid := by
  simp only [band006, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0048_valid,cell0049_valid,cell0050_valid,cell0051_valid,cell0052_valid,cell0053_valid,cell0054_valid,cell0055_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

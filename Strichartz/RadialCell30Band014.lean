module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch011
import all Strichartz.RadialCell30Batch011

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band014 : CellBand := ⟨(137/500),(139/500),[
⟨(0/1),(41/100),cell0112⟩,
⟨(41/100),(23/50),cell0113⟩,
⟨(23/50),(1/2),cell0114⟩,
⟨(1/2),(11/20),cell0115⟩,
⟨(11/20),(3/5),cell0116⟩,
⟨(3/5),(17/25),cell0117⟩,
⟨(17/25),(4/5),cell0118⟩,
⟨(4/5),(1/1),cell0119⟩]⟩
theorem band014_valid : ∀c∈band014.value,c.value.Valid := by
  simp only [band014, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0112_valid,cell0113_valid,cell0114_valid,cell0115_valid,cell0116_valid,cell0117_valid,cell0118_valid,cell0119_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

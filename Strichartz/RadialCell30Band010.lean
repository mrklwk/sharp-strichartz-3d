module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch008
import all Strichartz.RadialCell30Batch008

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band010 : CellBand := ⟨(129/500),(131/500),[
⟨(0/1),(41/100),cell0080⟩,
⟨(41/100),(23/50),cell0081⟩,
⟨(23/50),(1/2),cell0082⟩,
⟨(1/2),(11/20),cell0083⟩,
⟨(11/20),(3/5),cell0084⟩,
⟨(3/5),(17/25),cell0085⟩,
⟨(17/25),(4/5),cell0086⟩,
⟨(4/5),(1/1),cell0087⟩]⟩
theorem band010_valid : ∀c∈band010.value,c.value.Valid := by
  simp only [band010, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0080_valid,cell0081_valid,cell0082_valid,cell0083_valid,cell0084_valid,cell0085_valid,cell0086_valid,cell0087_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

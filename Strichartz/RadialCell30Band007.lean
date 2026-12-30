module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch005
import all Strichartz.RadialCell30Batch005
public import Strichartz.RadialCell30Batch006
import all Strichartz.RadialCell30Batch006

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band007 : CellBand := ⟨(123/500),(1/4),[
⟨(0/1),(41/100),cell0056⟩,
⟨(41/100),(23/50),cell0057⟩,
⟨(23/50),(1/2),cell0058⟩,
⟨(1/2),(11/20),cell0059⟩,
⟨(11/20),(3/5),cell0060⟩,
⟨(3/5),(17/25),cell0061⟩,
⟨(17/25),(4/5),cell0062⟩,
⟨(4/5),(1/1),cell0063⟩]⟩
theorem band007_valid : ∀c∈band007.value,c.value.Valid := by
  simp only [band007, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0056_valid,cell0057_valid,cell0058_valid,cell0059_valid,cell0060_valid,cell0061_valid,cell0062_valid,cell0063_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

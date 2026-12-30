module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch022
import all Strichartz.RadialCell30Batch022
public import Strichartz.RadialCell30Batch023
import all Strichartz.RadialCell30Batch023

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band028 : CellBand := ⟨(41/125),(83/250),[
⟨(0/1),(41/100),cell0224⟩,
⟨(41/100),(23/50),cell0225⟩,
⟨(23/50),(1/2),cell0226⟩,
⟨(1/2),(11/20),cell0227⟩,
⟨(11/20),(3/5),cell0228⟩,
⟨(3/5),(17/25),cell0229⟩,
⟨(17/25),(4/5),cell0230⟩,
⟨(4/5),(1/1),cell0231⟩]⟩
theorem band028_valid : ∀c∈band028.value,c.value.Valid := by
  simp only [band028, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0224_valid,cell0225_valid,cell0226_valid,cell0227_valid,cell0228_valid,cell0229_valid,cell0230_valid,cell0231_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

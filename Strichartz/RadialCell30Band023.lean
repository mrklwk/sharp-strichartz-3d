module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch018
import all Strichartz.RadialCell30Batch018
public import Strichartz.RadialCell30Batch019
import all Strichartz.RadialCell30Batch019

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band023 : CellBand := ⟨(77/250),(39/125),[
⟨(0/1),(41/100),cell0184⟩,
⟨(41/100),(23/50),cell0185⟩,
⟨(23/50),(1/2),cell0186⟩,
⟨(1/2),(11/20),cell0187⟩,
⟨(11/20),(3/5),cell0188⟩,
⟨(3/5),(17/25),cell0189⟩,
⟨(17/25),(4/5),cell0190⟩,
⟨(4/5),(1/1),cell0191⟩]⟩
theorem band023_valid : ∀c∈band023.value,c.value.Valid := by
  simp only [band023, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0184_valid,cell0185_valid,cell0186_valid,cell0187_valid,cell0188_valid,cell0189_valid,cell0190_valid,cell0191_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

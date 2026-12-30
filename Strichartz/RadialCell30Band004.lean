module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch003
import all Strichartz.RadialCell30Batch003

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band004 : CellBand := ⟨(117/500),(119/500),[
⟨(0/1),(41/100),cell0032⟩,
⟨(41/100),(23/50),cell0033⟩,
⟨(23/50),(1/2),cell0034⟩,
⟨(1/2),(11/20),cell0035⟩,
⟨(11/20),(3/5),cell0036⟩,
⟨(3/5),(17/25),cell0037⟩,
⟨(17/25),(4/5),cell0038⟩,
⟨(4/5),(1/1),cell0039⟩]⟩
theorem band004_valid : ∀c∈band004.value,c.value.Valid := by
  simp only [band004, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0032_valid,cell0033_valid,cell0034_valid,cell0035_valid,cell0036_valid,cell0037_valid,cell0038_valid,cell0039_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

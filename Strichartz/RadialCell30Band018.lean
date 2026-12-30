module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch014
import all Strichartz.RadialCell30Batch014
public import Strichartz.RadialCell30Batch015
import all Strichartz.RadialCell30Batch015

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band018 : CellBand := ⟨(29/100),(147/500),[
⟨(0/1),(41/100),cell0144⟩,
⟨(41/100),(23/50),cell0145⟩,
⟨(23/50),(1/2),cell0146⟩,
⟨(1/2),(11/20),cell0147⟩,
⟨(11/20),(3/5),cell0148⟩,
⟨(3/5),(17/25),cell0149⟩,
⟨(17/25),(4/5),cell0150⟩,
⟨(4/5),(1/1),cell0151⟩]⟩
theorem band018_valid : ∀c∈band018.value,c.value.Valid := by
  simp only [band018, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0144_valid,cell0145_valid,cell0146_valid,cell0147_valid,cell0148_valid,cell0149_valid,cell0150_valid,cell0151_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

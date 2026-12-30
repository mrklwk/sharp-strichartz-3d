module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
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
def band024 : CellBand := ⟨(39/125),(79/250),[
⟨(0/1),(41/100),cell0192⟩,
⟨(41/100),(23/50),cell0193⟩,
⟨(23/50),(1/2),cell0194⟩,
⟨(1/2),(11/20),cell0195⟩,
⟨(11/20),(3/5),cell0196⟩,
⟨(3/5),(17/25),cell0197⟩,
⟨(17/25),(4/5),cell0198⟩,
⟨(4/5),(1/1),cell0199⟩]⟩
theorem band024_valid : ∀c∈band024.value,c.value.Valid := by
  simp only [band024, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0192_valid,cell0193_valid,cell0194_valid,cell0195_valid,cell0196_valid,cell0197_valid,cell0198_valid,cell0199_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

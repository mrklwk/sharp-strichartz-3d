module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch009
import all Strichartz.RadialCell30Batch009
public import Strichartz.RadialCell30Batch010
import all Strichartz.RadialCell30Batch010

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band012 : CellBand := ⟨(133/500),(27/100),[
⟨(0/1),(41/100),cell0096⟩,
⟨(41/100),(23/50),cell0097⟩,
⟨(23/50),(1/2),cell0098⟩,
⟨(1/2),(11/20),cell0099⟩,
⟨(11/20),(3/5),cell0100⟩,
⟨(3/5),(17/25),cell0101⟩,
⟨(17/25),(4/5),cell0102⟩,
⟨(4/5),(1/1),cell0103⟩]⟩
theorem band012_valid : ∀c∈band012.value,c.value.Valid := by
  simp only [band012, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0096_valid,cell0097_valid,cell0098_valid,cell0099_valid,cell0100_valid,cell0101_valid,cell0102_valid,cell0103_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

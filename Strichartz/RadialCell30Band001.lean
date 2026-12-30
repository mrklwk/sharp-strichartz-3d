module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch000
import all Strichartz.RadialCell30Batch000
public import Strichartz.RadialCell30Batch001
import all Strichartz.RadialCell30Batch001

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band001 : CellBand := ⟨(111/500),(113/500),[
⟨(0/1),(41/100),cell0008⟩,
⟨(41/100),(23/50),cell0009⟩,
⟨(23/50),(1/2),cell0010⟩,
⟨(1/2),(11/20),cell0011⟩,
⟨(11/20),(3/5),cell0012⟩,
⟨(3/5),(17/25),cell0013⟩,
⟨(17/25),(4/5),cell0014⟩,
⟨(4/5),(1/1),cell0015⟩]⟩
theorem band001_valid : ∀c∈band001.value,c.value.Valid := by
  simp only [band001, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0008_valid,cell0009_valid,cell0010_valid,cell0011_valid,cell0012_valid,cell0013_valid,cell0014_valid,cell0015_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

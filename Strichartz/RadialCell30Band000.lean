module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch000
import all Strichartz.RadialCell30Batch000

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band000 : CellBand := ⟨(109/500),(111/500),[
⟨(0/1),(41/100),cell0000⟩,
⟨(41/100),(23/50),cell0001⟩,
⟨(23/50),(1/2),cell0002⟩,
⟨(1/2),(11/20),cell0003⟩,
⟨(11/20),(3/5),cell0004⟩,
⟨(3/5),(17/25),cell0005⟩,
⟨(17/25),(4/5),cell0006⟩,
⟨(4/5),(1/1),cell0007⟩]⟩
theorem band000_valid : ∀c∈band000.value,c.value.Valid := by
  simp only [band000, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0000_valid,cell0001_valid,cell0002_valid,cell0003_valid,cell0004_valid,cell0005_valid,cell0006_valid,cell0007_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

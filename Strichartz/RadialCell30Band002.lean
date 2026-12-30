module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch001
import all Strichartz.RadialCell30Batch001
public import Strichartz.RadialCell30Batch002
import all Strichartz.RadialCell30Batch002

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band002 : CellBand := ⟨(113/500),(23/100),[
⟨(0/1),(41/100),cell0016⟩,
⟨(41/100),(23/50),cell0017⟩,
⟨(23/50),(1/2),cell0018⟩,
⟨(1/2),(11/20),cell0019⟩,
⟨(11/20),(3/5),cell0020⟩,
⟨(3/5),(17/25),cell0021⟩,
⟨(17/25),(4/5),cell0022⟩,
⟨(4/5),(1/1),cell0023⟩]⟩
theorem band002_valid : ∀c∈band002.value,c.value.Valid := by
  simp only [band002, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0016_valid,cell0017_valid,cell0018_valid,cell0019_valid,cell0020_valid,cell0021_valid,cell0022_valid,cell0023_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

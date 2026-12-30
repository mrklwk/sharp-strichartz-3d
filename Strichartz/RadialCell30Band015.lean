module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch012
import all Strichartz.RadialCell30Batch012

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band015 : CellBand := ⟨(139/500),(141/500),[
⟨(0/1),(41/100),cell0120⟩,
⟨(41/100),(23/50),cell0121⟩,
⟨(23/50),(1/2),cell0122⟩,
⟨(1/2),(11/20),cell0123⟩,
⟨(11/20),(3/5),cell0124⟩,
⟨(3/5),(17/25),cell0125⟩,
⟨(17/25),(4/5),cell0126⟩,
⟨(4/5),(1/1),cell0127⟩]⟩
theorem band015_valid : ∀c∈band015.value,c.value.Valid := by
  simp only [band015, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0120_valid,cell0121_valid,cell0122_valid,cell0123_valid,cell0124_valid,cell0125_valid,cell0126_valid,cell0127_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

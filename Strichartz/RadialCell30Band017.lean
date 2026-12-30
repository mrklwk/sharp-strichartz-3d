module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch013
import all Strichartz.RadialCell30Batch013
public import Strichartz.RadialCell30Batch014
import all Strichartz.RadialCell30Batch014

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band017 : CellBand := ⟨(143/500),(29/100),[
⟨(0/1),(41/100),cell0136⟩,
⟨(41/100),(23/50),cell0137⟩,
⟨(23/50),(1/2),cell0138⟩,
⟨(1/2),(11/20),cell0139⟩,
⟨(11/20),(3/5),cell0140⟩,
⟨(3/5),(17/25),cell0141⟩,
⟨(17/25),(4/5),cell0142⟩,
⟨(4/5),(1/1),cell0143⟩]⟩
theorem band017_valid : ∀c∈band017.value,c.value.Valid := by
  simp only [band017, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0136_valid,cell0137_valid,cell0138_valid,cell0139_valid,cell0140_valid,cell0141_valid,cell0142_valid,cell0143_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

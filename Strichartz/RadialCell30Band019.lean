module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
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
def band019 : CellBand := ⟨(147/500),(149/500),[
⟨(0/1),(41/100),cell0152⟩,
⟨(41/100),(23/50),cell0153⟩,
⟨(23/50),(1/2),cell0154⟩,
⟨(1/2),(11/20),cell0155⟩,
⟨(11/20),(3/5),cell0156⟩,
⟨(3/5),(17/25),cell0157⟩,
⟨(17/25),(4/5),cell0158⟩,
⟨(4/5),(1/1),cell0159⟩]⟩
theorem band019_valid : ∀c∈band019.value,c.value.Valid := by
  simp only [band019, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0152_valid,cell0153_valid,cell0154_valid,cell0155_valid,cell0156_valid,cell0157_valid,cell0158_valid,cell0159_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

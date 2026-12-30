module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch008
import all Strichartz.RadialCell30Batch008
public import Strichartz.RadialCell30Batch009
import all Strichartz.RadialCell30Batch009

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band011 : CellBand := ⟨(131/500),(133/500),[
⟨(0/1),(41/100),cell0088⟩,
⟨(41/100),(23/50),cell0089⟩,
⟨(23/50),(1/2),cell0090⟩,
⟨(1/2),(11/20),cell0091⟩,
⟨(11/20),(3/5),cell0092⟩,
⟨(3/5),(17/25),cell0093⟩,
⟨(17/25),(4/5),cell0094⟩,
⟨(4/5),(1/1),cell0095⟩]⟩
theorem band011_valid : ∀c∈band011.value,c.value.Valid := by
  simp only [band011, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0088_valid,cell0089_valid,cell0090_valid,cell0091_valid,cell0092_valid,cell0093_valid,cell0094_valid,cell0095_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

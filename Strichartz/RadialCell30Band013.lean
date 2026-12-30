module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch010
import all Strichartz.RadialCell30Batch010
public import Strichartz.RadialCell30Batch011
import all Strichartz.RadialCell30Batch011

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band013 : CellBand := ⟨(27/100),(137/500),[
⟨(0/1),(41/100),cell0104⟩,
⟨(41/100),(23/50),cell0105⟩,
⟨(23/50),(1/2),cell0106⟩,
⟨(1/2),(11/20),cell0107⟩,
⟨(11/20),(3/5),cell0108⟩,
⟨(3/5),(17/25),cell0109⟩,
⟨(17/25),(4/5),cell0110⟩,
⟨(4/5),(1/1),cell0111⟩]⟩
theorem band013_valid : ∀c∈band013.value,c.value.Valid := by
  simp only [band013, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0104_valid,cell0105_valid,cell0106_valid,cell0107_valid,cell0108_valid,cell0109_valid,cell0110_valid,cell0111_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

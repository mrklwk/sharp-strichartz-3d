module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch006
import all Strichartz.RadialCell30Batch006
public import Strichartz.RadialCell30Batch007
import all Strichartz.RadialCell30Batch007

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band008 : CellBand := ⟨(1/4),(127/500),[
⟨(0/1),(41/100),cell0064⟩,
⟨(41/100),(23/50),cell0065⟩,
⟨(23/50),(1/2),cell0066⟩,
⟨(1/2),(11/20),cell0067⟩,
⟨(11/20),(3/5),cell0068⟩,
⟨(3/5),(17/25),cell0069⟩,
⟨(17/25),(4/5),cell0070⟩,
⟨(4/5),(1/1),cell0071⟩]⟩
theorem band008_valid : ∀c∈band008.value,c.value.Valid := by
  simp only [band008, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0064_valid,cell0065_valid,cell0066_valid,cell0067_valid,cell0068_valid,cell0069_valid,cell0070_valid,cell0071_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

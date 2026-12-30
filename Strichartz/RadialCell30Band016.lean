module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch012
import all Strichartz.RadialCell30Batch012
public import Strichartz.RadialCell30Batch013
import all Strichartz.RadialCell30Batch013

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band016 : CellBand := ⟨(141/500),(143/500),[
⟨(0/1),(41/100),cell0128⟩,
⟨(41/100),(23/50),cell0129⟩,
⟨(23/50),(1/2),cell0130⟩,
⟨(1/2),(11/20),cell0131⟩,
⟨(11/20),(3/5),cell0132⟩,
⟨(3/5),(17/25),cell0133⟩,
⟨(17/25),(4/5),cell0134⟩,
⟨(4/5),(1/1),cell0135⟩]⟩
theorem band016_valid : ∀c∈band016.value,c.value.Valid := by
  simp only [band016, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0128_valid,cell0129_valid,cell0130_valid,cell0131_valid,cell0132_valid,cell0133_valid,cell0134_valid,cell0135_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

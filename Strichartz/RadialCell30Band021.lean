module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch016
import all Strichartz.RadialCell30Batch016
public import Strichartz.RadialCell30Batch017
import all Strichartz.RadialCell30Batch017

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band021 : CellBand := ⟨(3/10),(38/125),[
⟨(0/1),(41/100),cell0168⟩,
⟨(41/100),(23/50),cell0169⟩,
⟨(23/50),(1/2),cell0170⟩,
⟨(1/2),(11/20),cell0171⟩,
⟨(11/20),(3/5),cell0172⟩,
⟨(3/5),(17/25),cell0173⟩,
⟨(17/25),(4/5),cell0174⟩,
⟨(4/5),(1/1),cell0175⟩]⟩
theorem band021_valid : ∀c∈band021.value,c.value.Valid := by
  simp only [band021, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0168_valid,cell0169_valid,cell0170_valid,cell0171_valid,cell0172_valid,cell0173_valid,cell0174_valid,cell0175_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

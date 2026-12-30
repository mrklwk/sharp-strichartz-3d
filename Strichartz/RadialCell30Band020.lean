module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch016
import all Strichartz.RadialCell30Batch016

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band020 : CellBand := ⟨(149/500),(3/10),[
⟨(0/1),(41/100),cell0160⟩,
⟨(41/100),(23/50),cell0161⟩,
⟨(23/50),(1/2),cell0162⟩,
⟨(1/2),(11/20),cell0163⟩,
⟨(11/20),(3/5),cell0164⟩,
⟨(3/5),(17/25),cell0165⟩,
⟨(17/25),(4/5),cell0166⟩,
⟨(4/5),(1/1),cell0167⟩]⟩
theorem band020_valid : ∀c∈band020.value,c.value.Valid := by
  simp only [band020, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0160_valid,cell0161_valid,cell0162_valid,cell0163_valid,cell0164_valid,cell0165_valid,cell0166_valid,cell0167_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

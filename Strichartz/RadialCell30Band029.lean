module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch023
import all Strichartz.RadialCell30Batch023

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band029 : CellBand := ⟨(83/250),(42/125),[
⟨(0/1),(41/100),cell0232⟩,
⟨(41/100),(23/50),cell0233⟩,
⟨(23/50),(1/2),cell0234⟩,
⟨(1/2),(11/20),cell0235⟩,
⟨(11/20),(3/5),cell0236⟩,
⟨(3/5),(17/25),cell0237⟩,
⟨(17/25),(4/5),cell0238⟩,
⟨(4/5),(1/1),cell0239⟩]⟩
theorem band029_valid : ∀c∈band029.value,c.value.Valid := by
  simp only [band029, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0232_valid,cell0233_valid,cell0234_valid,cell0235_valid,cell0236_valid,cell0237_valid,cell0238_valid,cell0239_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch020
import all Strichartz.RadialCell30Batch020

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band025 : CellBand := ⟨(79/250),(8/25),[
⟨(0/1),(41/100),cell0200⟩,
⟨(41/100),(23/50),cell0201⟩,
⟨(23/50),(1/2),cell0202⟩,
⟨(1/2),(11/20),cell0203⟩,
⟨(11/20),(3/5),cell0204⟩,
⟨(3/5),(17/25),cell0205⟩,
⟨(17/25),(4/5),cell0206⟩,
⟨(4/5),(1/1),cell0207⟩]⟩
theorem band025_valid : ∀c∈band025.value,c.value.Valid := by
  simp only [band025, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0200_valid,cell0201_valid,cell0202_valid,cell0203_valid,cell0204_valid,cell0205_valid,cell0206_valid,cell0207_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

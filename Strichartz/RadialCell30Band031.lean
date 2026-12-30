module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch024
import all Strichartz.RadialCell30Batch024
public import Strichartz.RadialCell30Batch025
import all Strichartz.RadialCell30Batch025

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band031 : CellBand := ⟨(17/50),(43/125),[
⟨(0/1),(41/100),cell0248⟩,
⟨(41/100),(23/50),cell0249⟩,
⟨(23/50),(1/2),cell0250⟩,
⟨(1/2),(11/20),cell0251⟩,
⟨(11/20),(3/5),cell0252⟩,
⟨(3/5),(17/25),cell0253⟩,
⟨(17/25),(4/5),cell0254⟩,
⟨(4/5),(1/1),cell0255⟩]⟩
theorem band031_valid : ∀c∈band031.value,c.value.Valid := by
  simp only [band031, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0248_valid,cell0249_valid,cell0250_valid,cell0251_valid,cell0252_valid,cell0253_valid,cell0254_valid,cell0255_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch021
import all Strichartz.RadialCell30Batch021
public import Strichartz.RadialCell30Batch022
import all Strichartz.RadialCell30Batch022

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band027 : CellBand := ⟨(81/250),(41/125),[
⟨(0/1),(41/100),cell0216⟩,
⟨(41/100),(23/50),cell0217⟩,
⟨(23/50),(1/2),cell0218⟩,
⟨(1/2),(11/20),cell0219⟩,
⟨(11/20),(3/5),cell0220⟩,
⟨(3/5),(17/25),cell0221⟩,
⟨(17/25),(4/5),cell0222⟩,
⟨(4/5),(1/1),cell0223⟩]⟩
theorem band027_valid : ∀c∈band027.value,c.value.Valid := by
  simp only [band027, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0216_valid,cell0217_valid,cell0218_valid,cell0219_valid,cell0220_valid,cell0221_valid,cell0222_valid,cell0223_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

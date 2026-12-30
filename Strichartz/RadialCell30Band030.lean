module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch024
import all Strichartz.RadialCell30Batch024

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band030 : CellBand := ⟨(42/125),(17/50),[
⟨(0/1),(41/100),cell0240⟩,
⟨(41/100),(23/50),cell0241⟩,
⟨(23/50),(1/2),cell0242⟩,
⟨(1/2),(11/20),cell0243⟩,
⟨(11/20),(3/5),cell0244⟩,
⟨(3/5),(17/25),cell0245⟩,
⟨(17/25),(4/5),cell0246⟩,
⟨(4/5),(1/1),cell0247⟩]⟩
theorem band030_valid : ∀c∈band030.value,c.value.Valid := by
  simp only [band030, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0240_valid,cell0241_valid,cell0242_valid,cell0243_valid,cell0244_valid,cell0245_valid,cell0246_valid,cell0247_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

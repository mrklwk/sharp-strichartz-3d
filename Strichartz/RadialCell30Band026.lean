module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch020
import all Strichartz.RadialCell30Batch020
public import Strichartz.RadialCell30Batch021
import all Strichartz.RadialCell30Batch021

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band026 : CellBand := ⟨(8/25),(81/250),[
⟨(0/1),(41/100),cell0208⟩,
⟨(41/100),(23/50),cell0209⟩,
⟨(23/50),(1/2),cell0210⟩,
⟨(1/2),(11/20),cell0211⟩,
⟨(11/20),(3/5),cell0212⟩,
⟨(3/5),(17/25),cell0213⟩,
⟨(17/25),(4/5),cell0214⟩,
⟨(4/5),(1/1),cell0215⟩]⟩
theorem band026_valid : ∀c∈band026.value,c.value.Valid := by
  simp only [band026, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0208_valid,cell0209_valid,cell0210_valid,cell0211_valid,cell0212_valid,cell0213_valid,cell0214_valid,cell0215_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

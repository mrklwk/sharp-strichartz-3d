module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch017
import all Strichartz.RadialCell30Batch017
public import Strichartz.RadialCell30Batch018
import all Strichartz.RadialCell30Batch018

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band022 : CellBand := ⟨(38/125),(77/250),[
⟨(0/1),(41/100),cell0176⟩,
⟨(41/100),(23/50),cell0177⟩,
⟨(23/50),(1/2),cell0178⟩,
⟨(1/2),(11/20),cell0179⟩,
⟨(11/20),(3/5),cell0180⟩,
⟨(3/5),(17/25),cell0181⟩,
⟨(17/25),(4/5),cell0182⟩,
⟨(4/5),(1/1),cell0183⟩]⟩
theorem band022_valid : ∀c∈band022.value,c.value.Valid := by
  simp only [band022, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0176_valid,cell0177_valid,cell0178_valid,cell0179_valid,cell0180_valid,cell0181_valid,cell0182_valid,cell0183_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

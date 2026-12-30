module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch002
import all Strichartz.RadialCell30Batch002
public import Strichartz.RadialCell30Batch003
import all Strichartz.RadialCell30Batch003

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band003 : CellBand := ⟨(23/100),(117/500),[
⟨(0/1),(41/100),cell0024⟩,
⟨(41/100),(23/50),cell0025⟩,
⟨(23/50),(1/2),cell0026⟩,
⟨(1/2),(11/20),cell0027⟩,
⟨(11/20),(3/5),cell0028⟩,
⟨(3/5),(17/25),cell0029⟩,
⟨(17/25),(4/5),cell0030⟩,
⟨(4/5),(1/1),cell0031⟩]⟩
theorem band003_valid : ∀c∈band003.value,c.value.Valid := by
  simp only [band003, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0024_valid,cell0025_valid,cell0026_valid,cell0027_valid,cell0028_valid,cell0029_valid,cell0030_valid,cell0031_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

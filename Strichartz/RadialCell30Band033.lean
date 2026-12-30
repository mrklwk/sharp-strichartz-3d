module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch026
import all Strichartz.RadialCell30Batch026
public import Strichartz.RadialCell30Batch027
import all Strichartz.RadialCell30Batch027

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band033 : CellBand := ⟨(87/250),(44/125),[
⟨(0/1),(41/100),cell0267⟩,
⟨(41/100),(23/50),cell0268⟩,
⟨(23/50),(12/25),cell0269⟩,
⟨(12/25),(1/2),cell0270⟩,
⟨(1/2),(21/40),cell0271⟩,
⟨(21/40),(11/20),cell0272⟩,
⟨(11/20),(23/40),cell0273⟩,
⟨(23/40),(3/5),cell0274⟩,
⟨(3/5),(16/25),cell0275⟩,
⟨(16/25),(17/25),cell0276⟩,
⟨(17/25),(4/5),cell0277⟩,
⟨(4/5),(1/1),cell0278⟩]⟩
theorem band033_valid : ∀c∈band033.value,c.value.Valid := by
  simp only [band033, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0267_valid,cell0268_valid,cell0269_valid,cell0270_valid,cell0271_valid,cell0272_valid,cell0273_valid,cell0274_valid,cell0275_valid,cell0276_valid,cell0277_valid,cell0278_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

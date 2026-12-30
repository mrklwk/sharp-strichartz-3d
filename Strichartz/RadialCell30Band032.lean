module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch025
import all Strichartz.RadialCell30Batch025
public import Strichartz.RadialCell30Batch026
import all Strichartz.RadialCell30Batch026

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band032 : CellBand := ⟨(43/125),(87/250),[
⟨(0/1),(41/100),cell0256⟩,
⟨(41/100),(23/50),cell0257⟩,
⟨(23/50),(1/2),cell0258⟩,
⟨(1/2),(21/40),cell0259⟩,
⟨(21/40),(11/20),cell0260⟩,
⟨(11/20),(23/40),cell0261⟩,
⟨(23/40),(3/5),cell0262⟩,
⟨(3/5),(16/25),cell0263⟩,
⟨(16/25),(17/25),cell0264⟩,
⟨(17/25),(4/5),cell0265⟩,
⟨(4/5),(1/1),cell0266⟩]⟩
theorem band032_valid : ∀c∈band032.value,c.value.Valid := by
  simp only [band032, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0256_valid,cell0257_valid,cell0258_valid,cell0259_valid,cell0260_valid,cell0261_valid,cell0262_valid,cell0263_valid,cell0264_valid,cell0265_valid,cell0266_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

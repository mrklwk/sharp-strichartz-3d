module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch247
import all Strichartz.RadialCell30Batch247
public import Strichartz.RadialCell30Batch248
import all Strichartz.RadialCell30Batch248
public import Strichartz.RadialCell30Batch249
import all Strichartz.RadialCell30Batch249

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band086 : CellBand := ⟨(14/25),(281/500),[
⟨(0/1),(41/400),cell2478⟩,
⟨(41/400),(41/200),cell2479⟩,
⟨(41/200),(123/400),cell2480⟩,
⟨(123/400),(287/800),cell2481⟩,
⟨(287/800),(38437/100000),cell2482⟩,
⟨(38437/100000),(19859/50000),cell2483⟩,
⟨(19859/50000),(41/100),cell2484⟩,
⟨(41/100),(169/400),cell2485⟩,
⟨(169/400),(87/200),cell2486⟩,
⟨(87/200),(179/400),cell2487⟩,
⟨(179/400),(23/50),cell2488⟩,
⟨(23/50),(47/100),cell2489⟩,
⟨(47/100),(12/25),cell2490⟩,
⟨(12/25),(49/100),cell2491⟩,
⟨(49/100),(1/2),cell2492⟩,
⟨(1/2),(41/80),cell2493⟩,
⟨(41/80),(21/40),cell2494⟩,
⟨(21/40),(11/20),cell2495⟩,
⟨(11/20),(3/5),cell2496⟩,
⟨(3/5),(17/25),cell2497⟩,
⟨(17/25),(4/5),cell2498⟩,
⟨(4/5),(1/1),cell2499⟩]⟩
theorem band086_valid : ∀c∈band086.value,c.value.Valid := by
  simp only [band086, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell2478_valid,cell2479_valid,cell2480_valid,cell2481_valid,cell2482_valid,cell2483_valid,cell2484_valid,cell2485_valid,cell2486_valid,cell2487_valid,cell2488_valid,cell2489_valid,cell2490_valid,cell2491_valid,cell2492_valid,cell2493_valid,cell2494_valid,cell2495_valid,cell2496_valid,cell2497_valid,cell2498_valid,cell2499_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

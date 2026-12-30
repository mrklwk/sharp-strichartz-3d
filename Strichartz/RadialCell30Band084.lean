module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch242
import all Strichartz.RadialCell30Batch242
public import Strichartz.RadialCell30Batch243
import all Strichartz.RadialCell30Batch243
public import Strichartz.RadialCell30Batch244
import all Strichartz.RadialCell30Batch244
public import Strichartz.RadialCell30Batch245
import all Strichartz.RadialCell30Batch245

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band084 : CellBand := ⟨(69/125),(139/250),[
⟨(0/1),(41/400),cell2427⟩,
⟨(41/400),(41/200),cell2428⟩,
⟨(41/200),(123/400),cell2429⟩,
⟨(123/400),(287/800),cell2430⟩,
⟨(287/800),(38437/100000),cell2431⟩,
⟨(38437/100000),(19859/50000),cell2432⟩,
⟨(19859/50000),(41/100),cell2433⟩,
⟨(41/100),(169/400),cell2434⟩,
⟨(169/400),(87/200),cell2435⟩,
⟨(87/200),(353/800),cell2436⟩,
⟨(353/800),(179/400),cell2437⟩,
⟨(179/400),(363/800),cell2438⟩,
⟨(363/800),(23/50),cell2439⟩,
⟨(23/50),(47/100),cell2440⟩,
⟨(47/100),(12/25),cell2441⟩,
⟨(12/25),(49/100),cell2442⟩,
⟨(49/100),(1/2),cell2443⟩,
⟨(1/2),(41/80),cell2444⟩,
⟨(41/80),(21/40),cell2445⟩,
⟨(21/40),(43/80),cell2446⟩,
⟨(43/80),(11/20),cell2447⟩,
⟨(11/20),(23/40),cell2448⟩,
⟨(23/40),(3/5),cell2449⟩,
⟨(3/5),(17/25),cell2450⟩,
⟨(17/25),(4/5),cell2451⟩,
⟨(4/5),(1/1),cell2452⟩]⟩
theorem band084_valid : ∀c∈band084.value,c.value.Valid := by
  simp only [band084, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell2427_valid,cell2428_valid,cell2429_valid,cell2430_valid,cell2431_valid,cell2432_valid,cell2433_valid,cell2434_valid,cell2435_valid,cell2436_valid,cell2437_valid,cell2438_valid,cell2439_valid,cell2440_valid,cell2441_valid,cell2442_valid,cell2443_valid,cell2444_valid,cell2445_valid,cell2446_valid,cell2447_valid,cell2448_valid,cell2449_valid,cell2450_valid,cell2451_valid,cell2452_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

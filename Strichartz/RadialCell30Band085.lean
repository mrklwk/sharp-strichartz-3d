module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch245
import all Strichartz.RadialCell30Batch245
public import Strichartz.RadialCell30Batch246
import all Strichartz.RadialCell30Batch246
public import Strichartz.RadialCell30Batch247
import all Strichartz.RadialCell30Batch247

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band085 : CellBand := ⟨(139/250),(14/25),[
⟨(0/1),(41/400),cell2453⟩,
⟨(41/400),(41/200),cell2454⟩,
⟨(41/200),(123/400),cell2455⟩,
⟨(123/400),(287/800),cell2456⟩,
⟨(287/800),(38437/100000),cell2457⟩,
⟨(38437/100000),(19859/50000),cell2458⟩,
⟨(19859/50000),(41/100),cell2459⟩,
⟨(41/100),(169/400),cell2460⟩,
⟨(169/400),(87/200),cell2461⟩,
⟨(87/200),(179/400),cell2462⟩,
⟨(179/400),(363/800),cell2463⟩,
⟨(363/800),(23/50),cell2464⟩,
⟨(23/50),(47/100),cell2465⟩,
⟨(47/100),(12/25),cell2466⟩,
⟨(12/25),(49/100),cell2467⟩,
⟨(49/100),(1/2),cell2468⟩,
⟨(1/2),(41/80),cell2469⟩,
⟨(41/80),(21/40),cell2470⟩,
⟨(21/40),(43/80),cell2471⟩,
⟨(43/80),(11/20),cell2472⟩,
⟨(11/20),(23/40),cell2473⟩,
⟨(23/40),(3/5),cell2474⟩,
⟨(3/5),(17/25),cell2475⟩,
⟨(17/25),(4/5),cell2476⟩,
⟨(4/5),(1/1),cell2477⟩]⟩
theorem band085_valid : ∀c∈band085.value,c.value.Valid := by
  simp only [band085, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell2453_valid,cell2454_valid,cell2455_valid,cell2456_valid,cell2457_valid,cell2458_valid,cell2459_valid,cell2460_valid,cell2461_valid,cell2462_valid,cell2463_valid,cell2464_valid,cell2465_valid,cell2466_valid,cell2467_valid,cell2468_valid,cell2469_valid,cell2470_valid,cell2471_valid,cell2472_valid,cell2473_valid,cell2474_valid,cell2475_valid,cell2476_valid,cell2477_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

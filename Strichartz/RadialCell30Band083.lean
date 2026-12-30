module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch239
import all Strichartz.RadialCell30Batch239
public import Strichartz.RadialCell30Batch240
import all Strichartz.RadialCell30Batch240
public import Strichartz.RadialCell30Batch241
import all Strichartz.RadialCell30Batch241
public import Strichartz.RadialCell30Batch242
import all Strichartz.RadialCell30Batch242

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band083 : CellBand := ⟨(137/250),(69/125),[
⟨(0/1),(41/400),cell2397⟩,
⟨(41/400),(41/200),cell2398⟩,
⟨(41/200),(123/400),cell2399⟩,
⟨(123/400),(287/800),cell2400⟩,
⟨(287/800),(38437/100000),cell2401⟩,
⟨(38437/100000),(19859/50000),cell2402⟩,
⟨(19859/50000),(41/100),cell2403⟩,
⟨(41/100),(169/400),cell2404⟩,
⟨(169/400),(87/200),cell2405⟩,
⟨(87/200),(353/800),cell2406⟩,
⟨(353/800),(179/400),cell2407⟩,
⟨(179/400),(363/800),cell2408⟩,
⟨(363/800),(23/50),cell2409⟩,
⟨(23/50),(93/200),cell2410⟩,
⟨(93/200),(47/100),cell2411⟩,
⟨(47/100),(19/40),cell2412⟩,
⟨(19/40),(12/25),cell2413⟩,
⟨(12/25),(97/200),cell2414⟩,
⟨(97/200),(49/100),cell2415⟩,
⟨(49/100),(99/200),cell2416⟩,
⟨(99/200),(1/2),cell2417⟩,
⟨(1/2),(41/80),cell2418⟩,
⟨(41/80),(21/40),cell2419⟩,
⟨(21/40),(43/80),cell2420⟩,
⟨(43/80),(11/20),cell2421⟩,
⟨(11/20),(23/40),cell2422⟩,
⟨(23/40),(3/5),cell2423⟩,
⟨(3/5),(17/25),cell2424⟩,
⟨(17/25),(4/5),cell2425⟩,
⟨(4/5),(1/1),cell2426⟩]⟩
theorem band083_valid : ∀c∈band083.value,c.value.Valid := by
  simp only [band083, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell2397_valid,cell2398_valid,cell2399_valid,cell2400_valid,cell2401_valid,cell2402_valid,cell2403_valid,cell2404_valid,cell2405_valid,cell2406_valid,cell2407_valid,cell2408_valid,cell2409_valid,cell2410_valid,cell2411_valid,cell2412_valid,cell2413_valid,cell2414_valid,cell2415_valid,cell2416_valid,cell2417_valid,cell2418_valid,cell2419_valid,cell2420_valid,cell2421_valid,cell2422_valid,cell2423_valid,cell2424_valid,cell2425_valid,cell2426_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

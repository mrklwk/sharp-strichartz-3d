module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch229
import all Strichartz.RadialCell30Batch229
public import Strichartz.RadialCell30Batch230
import all Strichartz.RadialCell30Batch230
public import Strichartz.RadialCell30Batch231
import all Strichartz.RadialCell30Batch231
public import Strichartz.RadialCell30Batch232
import all Strichartz.RadialCell30Batch232

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band080 : CellBand := ⟨(67/125),(27/50),[
⟨(0/1),(41/200),cell2291⟩,
⟨(41/200),(123/400),cell2292⟩,
⟨(123/400),(287/800),cell2293⟩,
⟨(287/800),(38437/100000),cell2294⟩,
⟨(38437/100000),(19859/50000),cell2295⟩,
⟨(19859/50000),(41/100),cell2296⟩,
⟨(41/100),(169/400),cell2297⟩,
⟨(169/400),(343/800),cell2298⟩,
⟨(343/800),(87/200),cell2299⟩,
⟨(87/200),(353/800),cell2300⟩,
⟨(353/800),(179/400),cell2301⟩,
⟨(179/400),(363/800),cell2302⟩,
⟨(363/800),(45687/100000),cell2303⟩,
⟨(45687/100000),(23/50),cell2304⟩,
⟨(23/50),(93/200),cell2305⟩,
⟨(93/200),(47/100),cell2306⟩,
⟨(47/100),(19/40),cell2307⟩,
⟨(19/40),(12/25),cell2308⟩,
⟨(12/25),(97/200),cell2309⟩,
⟨(97/200),(49/100),cell2310⟩,
⟨(49/100),(99/200),cell2311⟩,
⟨(99/200),(1/2),cell2312⟩,
⟨(1/2),(81/160),cell2313⟩,
⟨(81/160),(41/80),cell2314⟩,
⟨(41/80),(83/160),cell2315⟩,
⟨(83/160),(21/40),cell2316⟩,
⟨(21/40),(17/32),cell2317⟩,
⟨(17/32),(43/80),cell2318⟩,
⟨(43/80),(87/160),cell2319⟩,
⟨(87/160),(11/20),cell2320⟩,
⟨(11/20),(9/16),cell2321⟩,
⟨(9/16),(23/40),cell2322⟩,
⟨(23/40),(3/5),cell2323⟩,
⟨(3/5),(16/25),cell2324⟩,
⟨(16/25),(17/25),cell2325⟩,
⟨(17/25),(4/5),cell2326⟩,
⟨(4/5),(1/1),cell2327⟩]⟩
theorem band080_valid : ∀c∈band080.value,c.value.Valid := by
  simp only [band080, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell2291_valid,cell2292_valid,cell2293_valid,cell2294_valid,cell2295_valid,cell2296_valid,cell2297_valid,cell2298_valid,cell2299_valid,cell2300_valid,cell2301_valid,cell2302_valid,cell2303_valid,cell2304_valid,cell2305_valid,cell2306_valid,cell2307_valid,cell2308_valid,cell2309_valid,cell2310_valid,cell2311_valid,cell2312_valid,cell2313_valid,cell2314_valid,cell2315_valid,cell2316_valid,cell2317_valid,cell2318_valid,cell2319_valid,cell2320_valid,cell2321_valid,cell2322_valid,cell2323_valid,cell2324_valid,cell2325_valid,cell2326_valid,cell2327_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch236
import all Strichartz.RadialCell30Batch236
public import Strichartz.RadialCell30Batch237
import all Strichartz.RadialCell30Batch237
public import Strichartz.RadialCell30Batch238
import all Strichartz.RadialCell30Batch238
public import Strichartz.RadialCell30Batch239
import all Strichartz.RadialCell30Batch239

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band082 : CellBand := ⟨(68/125),(137/250),[
⟨(0/1),(41/200),cell2365⟩,
⟨(41/200),(123/400),cell2366⟩,
⟨(123/400),(287/800),cell2367⟩,
⟨(287/800),(38437/100000),cell2368⟩,
⟨(38437/100000),(19859/50000),cell2369⟩,
⟨(19859/50000),(41/100),cell2370⟩,
⟨(41/100),(169/400),cell2371⟩,
⟨(169/400),(343/800),cell2372⟩,
⟨(343/800),(87/200),cell2373⟩,
⟨(87/200),(353/800),cell2374⟩,
⟨(353/800),(179/400),cell2375⟩,
⟨(179/400),(363/800),cell2376⟩,
⟨(363/800),(23/50),cell2377⟩,
⟨(23/50),(93/200),cell2378⟩,
⟨(93/200),(47/100),cell2379⟩,
⟨(47/100),(19/40),cell2380⟩,
⟨(19/40),(12/25),cell2381⟩,
⟨(12/25),(97/200),cell2382⟩,
⟨(97/200),(49/100),cell2383⟩,
⟨(49/100),(99/200),cell2384⟩,
⟨(99/200),(1/2),cell2385⟩,
⟨(1/2),(81/160),cell2386⟩,
⟨(81/160),(41/80),cell2387⟩,
⟨(41/80),(21/40),cell2388⟩,
⟨(21/40),(43/80),cell2389⟩,
⟨(43/80),(11/20),cell2390⟩,
⟨(11/20),(23/40),cell2391⟩,
⟨(23/40),(3/5),cell2392⟩,
⟨(3/5),(16/25),cell2393⟩,
⟨(16/25),(17/25),cell2394⟩,
⟨(17/25),(4/5),cell2395⟩,
⟨(4/5),(1/1),cell2396⟩]⟩
theorem band082_valid : ∀c∈band082.value,c.value.Valid := by
  simp only [band082, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell2365_valid,cell2366_valid,cell2367_valid,cell2368_valid,cell2369_valid,cell2370_valid,cell2371_valid,cell2372_valid,cell2373_valid,cell2374_valid,cell2375_valid,cell2376_valid,cell2377_valid,cell2378_valid,cell2379_valid,cell2380_valid,cell2381_valid,cell2382_valid,cell2383_valid,cell2384_valid,cell2385_valid,cell2386_valid,cell2387_valid,cell2388_valid,cell2389_valid,cell2390_valid,cell2391_valid,cell2392_valid,cell2393_valid,cell2394_valid,cell2395_valid,cell2396_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

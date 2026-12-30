module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch225
import all Strichartz.RadialCell30Batch225
public import Strichartz.RadialCell30Batch226
import all Strichartz.RadialCell30Batch226
public import Strichartz.RadialCell30Batch227
import all Strichartz.RadialCell30Batch227
public import Strichartz.RadialCell30Batch228
import all Strichartz.RadialCell30Batch228
public import Strichartz.RadialCell30Batch229
import all Strichartz.RadialCell30Batch229

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band079 : CellBand := ⟨(133/250),(67/125),[
⟨(0/1),(41/200),cell2253⟩,
⟨(41/200),(123/400),cell2254⟩,
⟨(123/400),(287/800),cell2255⟩,
⟨(287/800),(38437/100000),cell2256⟩,
⟨(38437/100000),(19859/50000),cell2257⟩,
⟨(19859/50000),(41/100),cell2258⟩,
⟨(41/100),(169/400),cell2259⟩,
⟨(169/400),(343/800),cell2260⟩,
⟨(343/800),(87/200),cell2261⟩,
⟨(87/200),(353/800),cell2262⟩,
⟨(353/800),(179/400),cell2263⟩,
⟨(179/400),(363/800),cell2264⟩,
⟨(363/800),(45687/100000),cell2265⟩,
⟨(45687/100000),(23/50),cell2266⟩,
⟨(23/50),(93/200),cell2267⟩,
⟨(93/200),(47/100),cell2268⟩,
⟨(47/100),(19/40),cell2269⟩,
⟨(19/40),(12/25),cell2270⟩,
⟨(12/25),(97/200),cell2271⟩,
⟨(97/200),(49/100),cell2272⟩,
⟨(49/100),(99/200),cell2273⟩,
⟨(99/200),(1/2),cell2274⟩,
⟨(1/2),(81/160),cell2275⟩,
⟨(81/160),(41/80),cell2276⟩,
⟨(41/80),(83/160),cell2277⟩,
⟨(83/160),(21/40),cell2278⟩,
⟨(21/40),(17/32),cell2279⟩,
⟨(17/32),(43/80),cell2280⟩,
⟨(43/80),(87/160),cell2281⟩,
⟨(87/160),(11/20),cell2282⟩,
⟨(11/20),(9/16),cell2283⟩,
⟨(9/16),(23/40),cell2284⟩,
⟨(23/40),(47/80),cell2285⟩,
⟨(47/80),(3/5),cell2286⟩,
⟨(3/5),(16/25),cell2287⟩,
⟨(16/25),(17/25),cell2288⟩,
⟨(17/25),(4/5),cell2289⟩,
⟨(4/5),(1/1),cell2290⟩]⟩
theorem band079_valid : ∀c∈band079.value,c.value.Valid := by
  simp only [band079, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell2253_valid,cell2254_valid,cell2255_valid,cell2256_valid,cell2257_valid,cell2258_valid,cell2259_valid,cell2260_valid,cell2261_valid,cell2262_valid,cell2263_valid,cell2264_valid,cell2265_valid,cell2266_valid,cell2267_valid,cell2268_valid,cell2269_valid,cell2270_valid,cell2271_valid,cell2272_valid,cell2273_valid,cell2274_valid,cell2275_valid,cell2276_valid,cell2277_valid,cell2278_valid,cell2279_valid,cell2280_valid,cell2281_valid,cell2282_valid,cell2283_valid,cell2284_valid,cell2285_valid,cell2286_valid,cell2287_valid,cell2288_valid,cell2289_valid,cell2290_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

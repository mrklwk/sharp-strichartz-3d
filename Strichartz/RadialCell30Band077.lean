module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch217
import all Strichartz.RadialCell30Batch217
public import Strichartz.RadialCell30Batch218
import all Strichartz.RadialCell30Batch218
public import Strichartz.RadialCell30Batch219
import all Strichartz.RadialCell30Batch219
public import Strichartz.RadialCell30Batch220
import all Strichartz.RadialCell30Batch220
public import Strichartz.RadialCell30Batch221
import all Strichartz.RadialCell30Batch221

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band077 : CellBand := ⟨(131/250),(66/125),[
⟨(0/1),(41/200),cell2174⟩,
⟨(41/200),(123/400),cell2175⟩,
⟨(123/400),(287/800),cell2176⟩,
⟨(287/800),(38437/100000),cell2177⟩,
⟨(38437/100000),(41/100),cell2178⟩,
⟨(41/100),(169/400),cell2179⟩,
⟨(169/400),(87/200),cell2180⟩,
⟨(87/200),(353/800),cell2181⟩,
⟨(353/800),(179/400),cell2182⟩,
⟨(179/400),(363/800),cell2183⟩,
⟨(363/800),(45687/100000),cell2184⟩,
⟨(45687/100000),(23/50),cell2185⟩,
⟨(23/50),(93/200),cell2186⟩,
⟨(93/200),(47/100),cell2187⟩,
⟨(47/100),(19/40),cell2188⟩,
⟨(19/40),(12/25),cell2189⟩,
⟨(12/25),(97/200),cell2190⟩,
⟨(97/200),(49/100),cell2191⟩,
⟨(49/100),(197/400),cell2192⟩,
⟨(197/400),(99/200),cell2193⟩,
⟨(99/200),(199/400),cell2194⟩,
⟨(199/400),(1/2),cell2195⟩,
⟨(1/2),(6289/12500),cell2196⟩,
⟨(6289/12500),(81/160),cell2197⟩,
⟨(81/160),(50937/100000),cell2198⟩,
⟨(50937/100000),(41/80),cell2199⟩,
⟨(41/80),(83/160),cell2200⟩,
⟨(83/160),(21/40),cell2201⟩,
⟨(21/40),(17/32),cell2202⟩,
⟨(17/32),(43/80),cell2203⟩,
⟨(43/80),(87/160),cell2204⟩,
⟨(87/160),(11/20),cell2205⟩,
⟨(11/20),(9/16),cell2206⟩,
⟨(9/16),(23/40),cell2207⟩,
⟨(23/40),(47/80),cell2208⟩,
⟨(47/80),(3/5),cell2209⟩,
⟨(3/5),(16/25),cell2210⟩,
⟨(16/25),(17/25),cell2211⟩,
⟨(17/25),(4/5),cell2212⟩,
⟨(4/5),(1/1),cell2213⟩]⟩
theorem band077_valid : ∀c∈band077.value,c.value.Valid := by
  simp only [band077, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell2174_valid,cell2175_valid,cell2176_valid,cell2177_valid,cell2178_valid,cell2179_valid,cell2180_valid,cell2181_valid,cell2182_valid,cell2183_valid,cell2184_valid,cell2185_valid,cell2186_valid,cell2187_valid,cell2188_valid,cell2189_valid,cell2190_valid,cell2191_valid,cell2192_valid,cell2193_valid,cell2194_valid,cell2195_valid,cell2196_valid,cell2197_valid,cell2198_valid,cell2199_valid,cell2200_valid,cell2201_valid,cell2202_valid,cell2203_valid,cell2204_valid,cell2205_valid,cell2206_valid,cell2207_valid,cell2208_valid,cell2209_valid,cell2210_valid,cell2211_valid,cell2212_valid,cell2213_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

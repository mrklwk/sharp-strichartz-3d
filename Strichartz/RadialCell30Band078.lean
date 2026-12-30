module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch221
import all Strichartz.RadialCell30Batch221
public import Strichartz.RadialCell30Batch222
import all Strichartz.RadialCell30Batch222
public import Strichartz.RadialCell30Batch223
import all Strichartz.RadialCell30Batch223
public import Strichartz.RadialCell30Batch224
import all Strichartz.RadialCell30Batch224
public import Strichartz.RadialCell30Batch225
import all Strichartz.RadialCell30Batch225

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band078 : CellBand := ⟨(66/125),(133/250),[
⟨(0/1),(41/200),cell2214⟩,
⟨(41/200),(123/400),cell2215⟩,
⟨(123/400),(287/800),cell2216⟩,
⟨(287/800),(38437/100000),cell2217⟩,
⟨(38437/100000),(41/100),cell2218⟩,
⟨(41/100),(169/400),cell2219⟩,
⟨(169/400),(343/800),cell2220⟩,
⟨(343/800),(87/200),cell2221⟩,
⟨(87/200),(353/800),cell2222⟩,
⟨(353/800),(179/400),cell2223⟩,
⟨(179/400),(363/800),cell2224⟩,
⟨(363/800),(45687/100000),cell2225⟩,
⟨(45687/100000),(23/50),cell2226⟩,
⟨(23/50),(93/200),cell2227⟩,
⟨(93/200),(47/100),cell2228⟩,
⟨(47/100),(19/40),cell2229⟩,
⟨(19/40),(12/25),cell2230⟩,
⟨(12/25),(97/200),cell2231⟩,
⟨(97/200),(49/100),cell2232⟩,
⟨(49/100),(99/200),cell2233⟩,
⟨(99/200),(199/400),cell2234⟩,
⟨(199/400),(1/2),cell2235⟩,
⟨(1/2),(6289/12500),cell2236⟩,
⟨(6289/12500),(81/160),cell2237⟩,
⟨(81/160),(41/80),cell2238⟩,
⟨(41/80),(83/160),cell2239⟩,
⟨(83/160),(21/40),cell2240⟩,
⟨(21/40),(17/32),cell2241⟩,
⟨(17/32),(43/80),cell2242⟩,
⟨(43/80),(87/160),cell2243⟩,
⟨(87/160),(11/20),cell2244⟩,
⟨(11/20),(9/16),cell2245⟩,
⟨(9/16),(23/40),cell2246⟩,
⟨(23/40),(47/80),cell2247⟩,
⟨(47/80),(3/5),cell2248⟩,
⟨(3/5),(16/25),cell2249⟩,
⟨(16/25),(17/25),cell2250⟩,
⟨(17/25),(4/5),cell2251⟩,
⟨(4/5),(1/1),cell2252⟩]⟩
theorem band078_valid : ∀c∈band078.value,c.value.Valid := by
  simp only [band078, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell2214_valid,cell2215_valid,cell2216_valid,cell2217_valid,cell2218_valid,cell2219_valid,cell2220_valid,cell2221_valid,cell2222_valid,cell2223_valid,cell2224_valid,cell2225_valid,cell2226_valid,cell2227_valid,cell2228_valid,cell2229_valid,cell2230_valid,cell2231_valid,cell2232_valid,cell2233_valid,cell2234_valid,cell2235_valid,cell2236_valid,cell2237_valid,cell2238_valid,cell2239_valid,cell2240_valid,cell2241_valid,cell2242_valid,cell2243_valid,cell2244_valid,cell2245_valid,cell2246_valid,cell2247_valid,cell2248_valid,cell2249_valid,cell2250_valid,cell2251_valid,cell2252_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

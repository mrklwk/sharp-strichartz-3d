module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch232
import all Strichartz.RadialCell30Batch232
public import Strichartz.RadialCell30Batch233
import all Strichartz.RadialCell30Batch233
public import Strichartz.RadialCell30Batch234
import all Strichartz.RadialCell30Batch234
public import Strichartz.RadialCell30Batch235
import all Strichartz.RadialCell30Batch235
public import Strichartz.RadialCell30Batch236
import all Strichartz.RadialCell30Batch236

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band081 : CellBand := ⟨(27/50),(68/125),[
⟨(0/1),(41/200),cell2328⟩,
⟨(41/200),(123/400),cell2329⟩,
⟨(123/400),(287/800),cell2330⟩,
⟨(287/800),(38437/100000),cell2331⟩,
⟨(38437/100000),(19859/50000),cell2332⟩,
⟨(19859/50000),(41/100),cell2333⟩,
⟨(41/100),(169/400),cell2334⟩,
⟨(169/400),(343/800),cell2335⟩,
⟨(343/800),(87/200),cell2336⟩,
⟨(87/200),(353/800),cell2337⟩,
⟨(353/800),(179/400),cell2338⟩,
⟨(179/400),(363/800),cell2339⟩,
⟨(363/800),(45687/100000),cell2340⟩,
⟨(45687/100000),(23/50),cell2341⟩,
⟨(23/50),(93/200),cell2342⟩,
⟨(93/200),(47/100),cell2343⟩,
⟨(47/100),(19/40),cell2344⟩,
⟨(19/40),(12/25),cell2345⟩,
⟨(12/25),(97/200),cell2346⟩,
⟨(97/200),(49/100),cell2347⟩,
⟨(49/100),(99/200),cell2348⟩,
⟨(99/200),(1/2),cell2349⟩,
⟨(1/2),(81/160),cell2350⟩,
⟨(81/160),(41/80),cell2351⟩,
⟨(41/80),(83/160),cell2352⟩,
⟨(83/160),(21/40),cell2353⟩,
⟨(21/40),(17/32),cell2354⟩,
⟨(17/32),(43/80),cell2355⟩,
⟨(43/80),(87/160),cell2356⟩,
⟨(87/160),(11/20),cell2357⟩,
⟨(11/20),(9/16),cell2358⟩,
⟨(9/16),(23/40),cell2359⟩,
⟨(23/40),(3/5),cell2360⟩,
⟨(3/5),(16/25),cell2361⟩,
⟨(16/25),(17/25),cell2362⟩,
⟨(17/25),(4/5),cell2363⟩,
⟨(4/5),(1/1),cell2364⟩]⟩
theorem band081_valid : ∀c∈band081.value,c.value.Valid := by
  simp only [band081, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell2328_valid,cell2329_valid,cell2330_valid,cell2331_valid,cell2332_valid,cell2333_valid,cell2334_valid,cell2335_valid,cell2336_valid,cell2337_valid,cell2338_valid,cell2339_valid,cell2340_valid,cell2341_valid,cell2342_valid,cell2343_valid,cell2344_valid,cell2345_valid,cell2346_valid,cell2347_valid,cell2348_valid,cell2349_valid,cell2350_valid,cell2351_valid,cell2352_valid,cell2353_valid,cell2354_valid,cell2355_valid,cell2356_valid,cell2357_valid,cell2358_valid,cell2359_valid,cell2360_valid,cell2361_valid,cell2362_valid,cell2363_valid,cell2364_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch204
import all Strichartz.RadialCell30Batch204
public import Strichartz.RadialCell30Batch205
import all Strichartz.RadialCell30Batch205
public import Strichartz.RadialCell30Batch206
import all Strichartz.RadialCell30Batch206
public import Strichartz.RadialCell30Batch207
import all Strichartz.RadialCell30Batch207
public import Strichartz.RadialCell30Batch208
import all Strichartz.RadialCell30Batch208

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band074 : CellBand := ⟨(64/125),(129/250),[
⟨(0/1),(41/200),cell2043⟩,
⟨(41/200),(123/400),cell2044⟩,
⟨(123/400),(287/800),cell2045⟩,
⟨(287/800),(38437/100000),cell2046⟩,
⟨(38437/100000),(41/100),cell2047⟩,
⟨(41/100),(169/400),cell2048⟩,
⟨(169/400),(87/200),cell2049⟩,
⟨(87/200),(353/800),cell2050⟩,
⟨(353/800),(179/400),cell2051⟩,
⟨(179/400),(363/800),cell2052⟩,
⟨(363/800),(45687/100000),cell2053⟩,
⟨(45687/100000),(23/50),cell2054⟩,
⟨(23/50),(93/200),cell2055⟩,
⟨(93/200),(47/100),cell2056⟩,
⟨(47/100),(19/40),cell2057⟩,
⟨(19/40),(12/25),cell2058⟩,
⟨(12/25),(97/200),cell2059⟩,
⟨(97/200),(49/100),cell2060⟩,
⟨(49/100),(197/400),cell2061⟩,
⟨(197/400),(99/200),cell2062⟩,
⟨(99/200),(199/400),cell2063⟩,
⟨(199/400),(1/2),cell2064⟩,
⟨(1/2),(6289/12500),cell2065⟩,
⟨(6289/12500),(81/160),cell2066⟩,
⟨(81/160),(50937/100000),cell2067⟩,
⟨(50937/100000),(41/80),cell2068⟩,
⟨(41/80),(25781/50000),cell2069⟩,
⟨(25781/50000),(83/160),cell2070⟩,
⟨(83/160),(21/40),cell2071⟩,
⟨(21/40),(17/32),cell2072⟩,
⟨(17/32),(43/80),cell2073⟩,
⟨(43/80),(27031/50000),cell2074⟩,
⟨(27031/50000),(87/160),cell2075⟩,
⟨(87/160),(54687/100000),cell2076⟩,
⟨(54687/100000),(11/20),cell2077⟩,
⟨(11/20),(89/160),cell2078⟩,
⟨(89/160),(9/16),cell2079⟩,
⟨(9/16),(23/40),cell2080⟩,
⟨(23/40),(47/80),cell2081⟩,
⟨(47/80),(3/5),cell2082⟩,
⟨(3/5),(31/50),cell2083⟩,
⟨(31/50),(16/25),cell2084⟩,
⟨(16/25),(17/25),cell2085⟩,
⟨(17/25),(4/5),cell2086⟩,
⟨(4/5),(1/1),cell2087⟩]⟩
theorem band074_valid : ∀c∈band074.value,c.value.Valid := by
  simp only [band074, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell2043_valid,cell2044_valid,cell2045_valid,cell2046_valid,cell2047_valid,cell2048_valid,cell2049_valid,cell2050_valid,cell2051_valid,cell2052_valid,cell2053_valid,cell2054_valid,cell2055_valid,cell2056_valid,cell2057_valid,cell2058_valid,cell2059_valid,cell2060_valid,cell2061_valid,cell2062_valid,cell2063_valid,cell2064_valid,cell2065_valid,cell2066_valid,cell2067_valid,cell2068_valid,cell2069_valid,cell2070_valid,cell2071_valid,cell2072_valid,cell2073_valid,cell2074_valid,cell2075_valid,cell2076_valid,cell2077_valid,cell2078_valid,cell2079_valid,cell2080_valid,cell2081_valid,cell2082_valid,cell2083_valid,cell2084_valid,cell2085_valid,cell2086_valid,cell2087_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

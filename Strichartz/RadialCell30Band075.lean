module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch208
import all Strichartz.RadialCell30Batch208
public import Strichartz.RadialCell30Batch209
import all Strichartz.RadialCell30Batch209
public import Strichartz.RadialCell30Batch210
import all Strichartz.RadialCell30Batch210
public import Strichartz.RadialCell30Batch211
import all Strichartz.RadialCell30Batch211
public import Strichartz.RadialCell30Batch212
import all Strichartz.RadialCell30Batch212
public import Strichartz.RadialCell30Batch213
import all Strichartz.RadialCell30Batch213

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band075 : CellBand := ⟨(129/250),(13/25),[
⟨(0/1),(41/200),cell2088⟩,
⟨(41/200),(123/400),cell2089⟩,
⟨(123/400),(287/800),cell2090⟩,
⟨(287/800),(38437/100000),cell2091⟩,
⟨(38437/100000),(41/100),cell2092⟩,
⟨(41/100),(169/400),cell2093⟩,
⟨(169/400),(87/200),cell2094⟩,
⟨(87/200),(353/800),cell2095⟩,
⟨(353/800),(179/400),cell2096⟩,
⟨(179/400),(363/800),cell2097⟩,
⟨(363/800),(45687/100000),cell2098⟩,
⟨(45687/100000),(23/50),cell2099⟩,
⟨(23/50),(93/200),cell2100⟩,
⟨(93/200),(47/100),cell2101⟩,
⟨(47/100),(19/40),cell2102⟩,
⟨(19/40),(12/25),cell2103⟩,
⟨(12/25),(97/200),cell2104⟩,
⟨(97/200),(49/100),cell2105⟩,
⟨(49/100),(197/400),cell2106⟩,
⟨(197/400),(99/200),cell2107⟩,
⟨(99/200),(199/400),cell2108⟩,
⟨(199/400),(1/2),cell2109⟩,
⟨(1/2),(6289/12500),cell2110⟩,
⟨(6289/12500),(81/160),cell2111⟩,
⟨(81/160),(50937/100000),cell2112⟩,
⟨(50937/100000),(41/80),cell2113⟩,
⟨(41/80),(25781/50000),cell2114⟩,
⟨(25781/50000),(83/160),cell2115⟩,
⟨(83/160),(21/40),cell2116⟩,
⟨(21/40),(17/32),cell2117⟩,
⟨(17/32),(43/80),cell2118⟩,
⟨(43/80),(87/160),cell2119⟩,
⟨(87/160),(54687/100000),cell2120⟩,
⟨(54687/100000),(11/20),cell2121⟩,
⟨(11/20),(89/160),cell2122⟩,
⟨(89/160),(9/16),cell2123⟩,
⟨(9/16),(23/40),cell2124⟩,
⟨(23/40),(47/80),cell2125⟩,
⟨(47/80),(3/5),cell2126⟩,
⟨(3/5),(31/50),cell2127⟩,
⟨(31/50),(16/25),cell2128⟩,
⟨(16/25),(17/25),cell2129⟩,
⟨(17/25),(4/5),cell2130⟩,
⟨(4/5),(1/1),cell2131⟩]⟩
theorem band075_valid : ∀c∈band075.value,c.value.Valid := by
  simp only [band075, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell2088_valid,cell2089_valid,cell2090_valid,cell2091_valid,cell2092_valid,cell2093_valid,cell2094_valid,cell2095_valid,cell2096_valid,cell2097_valid,cell2098_valid,cell2099_valid,cell2100_valid,cell2101_valid,cell2102_valid,cell2103_valid,cell2104_valid,cell2105_valid,cell2106_valid,cell2107_valid,cell2108_valid,cell2109_valid,cell2110_valid,cell2111_valid,cell2112_valid,cell2113_valid,cell2114_valid,cell2115_valid,cell2116_valid,cell2117_valid,cell2118_valid,cell2119_valid,cell2120_valid,cell2121_valid,cell2122_valid,cell2123_valid,cell2124_valid,cell2125_valid,cell2126_valid,cell2127_valid,cell2128_valid,cell2129_valid,cell2130_valid,cell2131_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch146
import all Strichartz.RadialCell30Batch146
public import Strichartz.RadialCell30Batch147
import all Strichartz.RadialCell30Batch147
public import Strichartz.RadialCell30Batch148
import all Strichartz.RadialCell30Batch148
public import Strichartz.RadialCell30Batch149
import all Strichartz.RadialCell30Batch149

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band057 : CellBand := ⟨(111/250),(56/125),[
⟨(0/1),(41/200),cell1464⟩,
⟨(41/200),(123/400),cell1465⟩,
⟨(123/400),(287/800),cell1466⟩,
⟨(287/800),(41/100),cell1467⟩,
⟨(41/100),(87/200),cell1468⟩,
⟨(87/200),(179/400),cell1469⟩,
⟨(179/400),(23/50),cell1470⟩,
⟨(23/50),(47/100),cell1471⟩,
⟨(47/100),(12/25),cell1472⟩,
⟨(12/25),(49/100),cell1473⟩,
⟨(49/100),(99/200),cell1474⟩,
⟨(99/200),(1/2),cell1475⟩,
⟨(1/2),(81/160),cell1476⟩,
⟨(81/160),(41/80),cell1477⟩,
⟨(41/80),(83/160),cell1478⟩,
⟨(83/160),(21/40),cell1479⟩,
⟨(21/40),(17/32),cell1480⟩,
⟨(17/32),(43/80),cell1481⟩,
⟨(43/80),(87/160),cell1482⟩,
⟨(87/160),(11/20),cell1483⟩,
⟨(11/20),(89/160),cell1484⟩,
⟨(89/160),(9/16),cell1485⟩,
⟨(9/16),(23/40),cell1486⟩,
⟨(23/40),(47/80),cell1487⟩,
⟨(47/80),(3/5),cell1488⟩,
⟨(3/5),(31/50),cell1489⟩,
⟨(31/50),(16/25),cell1490⟩,
⟨(16/25),(17/25),cell1491⟩,
⟨(17/25),(4/5),cell1492⟩,
⟨(4/5),(1/1),cell1493⟩]⟩
theorem band057_valid : ∀c∈band057.value,c.value.Valid := by
  simp only [band057, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1464_valid,cell1465_valid,cell1466_valid,cell1467_valid,cell1468_valid,cell1469_valid,cell1470_valid,cell1471_valid,cell1472_valid,cell1473_valid,cell1474_valid,cell1475_valid,cell1476_valid,cell1477_valid,cell1478_valid,cell1479_valid,cell1480_valid,cell1481_valid,cell1482_valid,cell1483_valid,cell1484_valid,cell1485_valid,cell1486_valid,cell1487_valid,cell1488_valid,cell1489_valid,cell1490_valid,cell1491_valid,cell1492_valid,cell1493_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

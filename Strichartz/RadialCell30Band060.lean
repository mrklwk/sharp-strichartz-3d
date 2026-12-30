module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch155
import all Strichartz.RadialCell30Batch155
public import Strichartz.RadialCell30Batch156
import all Strichartz.RadialCell30Batch156
public import Strichartz.RadialCell30Batch157
import all Strichartz.RadialCell30Batch157
public import Strichartz.RadialCell30Batch158
import all Strichartz.RadialCell30Batch158

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band060 : CellBand := ⟨(57/125),(23/50),[
⟨(0/1),(41/400),cell1554⟩,
⟨(41/400),(41/200),cell1555⟩,
⟨(41/200),(123/400),cell1556⟩,
⟨(123/400),(287/800),cell1557⟩,
⟨(287/800),(41/100),cell1558⟩,
⟨(41/100),(87/200),cell1559⟩,
⟨(87/200),(179/400),cell1560⟩,
⟨(179/400),(23/50),cell1561⟩,
⟨(23/50),(47/100),cell1562⟩,
⟨(47/100),(12/25),cell1563⟩,
⟨(12/25),(49/100),cell1564⟩,
⟨(49/100),(99/200),cell1565⟩,
⟨(99/200),(1/2),cell1566⟩,
⟨(1/2),(81/160),cell1567⟩,
⟨(81/160),(41/80),cell1568⟩,
⟨(41/80),(83/160),cell1569⟩,
⟨(83/160),(21/40),cell1570⟩,
⟨(21/40),(17/32),cell1571⟩,
⟨(17/32),(43/80),cell1572⟩,
⟨(43/80),(87/160),cell1573⟩,
⟨(87/160),(11/20),cell1574⟩,
⟨(11/20),(9/16),cell1575⟩,
⟨(9/16),(23/40),cell1576⟩,
⟨(23/40),(47/80),cell1577⟩,
⟨(47/80),(3/5),cell1578⟩,
⟨(3/5),(31/50),cell1579⟩,
⟨(31/50),(16/25),cell1580⟩,
⟨(16/25),(17/25),cell1581⟩,
⟨(17/25),(4/5),cell1582⟩,
⟨(4/5),(1/1),cell1583⟩]⟩
theorem band060_valid : ∀c∈band060.value,c.value.Valid := by
  simp only [band060, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1554_valid,cell1555_valid,cell1556_valid,cell1557_valid,cell1558_valid,cell1559_valid,cell1560_valid,cell1561_valid,cell1562_valid,cell1563_valid,cell1564_valid,cell1565_valid,cell1566_valid,cell1567_valid,cell1568_valid,cell1569_valid,cell1570_valid,cell1571_valid,cell1572_valid,cell1573_valid,cell1574_valid,cell1575_valid,cell1576_valid,cell1577_valid,cell1578_valid,cell1579_valid,cell1580_valid,cell1581_valid,cell1582_valid,cell1583_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

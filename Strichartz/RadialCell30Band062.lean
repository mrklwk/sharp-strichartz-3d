module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch161
import all Strichartz.RadialCell30Batch161
public import Strichartz.RadialCell30Batch162
import all Strichartz.RadialCell30Batch162
public import Strichartz.RadialCell30Batch163
import all Strichartz.RadialCell30Batch163
public import Strichartz.RadialCell30Batch164
import all Strichartz.RadialCell30Batch164

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band062 : CellBand := ⟨(58/125),(117/250),[
⟨(0/1),(41/400),cell1614⟩,
⟨(41/400),(41/200),cell1615⟩,
⟨(41/200),(123/400),cell1616⟩,
⟨(123/400),(287/800),cell1617⟩,
⟨(287/800),(41/100),cell1618⟩,
⟨(41/100),(87/200),cell1619⟩,
⟨(87/200),(179/400),cell1620⟩,
⟨(179/400),(23/50),cell1621⟩,
⟨(23/50),(47/100),cell1622⟩,
⟨(47/100),(12/25),cell1623⟩,
⟨(12/25),(49/100),cell1624⟩,
⟨(49/100),(99/200),cell1625⟩,
⟨(99/200),(1/2),cell1626⟩,
⟨(1/2),(81/160),cell1627⟩,
⟨(81/160),(41/80),cell1628⟩,
⟨(41/80),(83/160),cell1629⟩,
⟨(83/160),(21/40),cell1630⟩,
⟨(21/40),(17/32),cell1631⟩,
⟨(17/32),(43/80),cell1632⟩,
⟨(43/80),(87/160),cell1633⟩,
⟨(87/160),(11/20),cell1634⟩,
⟨(11/20),(9/16),cell1635⟩,
⟨(9/16),(23/40),cell1636⟩,
⟨(23/40),(47/80),cell1637⟩,
⟨(47/80),(3/5),cell1638⟩,
⟨(3/5),(31/50),cell1639⟩,
⟨(31/50),(16/25),cell1640⟩,
⟨(16/25),(17/25),cell1641⟩,
⟨(17/25),(4/5),cell1642⟩,
⟨(4/5),(1/1),cell1643⟩]⟩
theorem band062_valid : ∀c∈band062.value,c.value.Valid := by
  simp only [band062, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1614_valid,cell1615_valid,cell1616_valid,cell1617_valid,cell1618_valid,cell1619_valid,cell1620_valid,cell1621_valid,cell1622_valid,cell1623_valid,cell1624_valid,cell1625_valid,cell1626_valid,cell1627_valid,cell1628_valid,cell1629_valid,cell1630_valid,cell1631_valid,cell1632_valid,cell1633_valid,cell1634_valid,cell1635_valid,cell1636_valid,cell1637_valid,cell1638_valid,cell1639_valid,cell1640_valid,cell1641_valid,cell1642_valid,cell1643_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch170
import all Strichartz.RadialCell30Batch170
public import Strichartz.RadialCell30Batch171
import all Strichartz.RadialCell30Batch171
public import Strichartz.RadialCell30Batch172
import all Strichartz.RadialCell30Batch172
public import Strichartz.RadialCell30Batch173
import all Strichartz.RadialCell30Batch173

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band065 : CellBand := ⟨(119/250),(12/25),[
⟨(0/1),(41/800),cell1704⟩,
⟨(41/800),(41/400),cell1705⟩,
⟨(41/400),(41/200),cell1706⟩,
⟨(41/200),(123/400),cell1707⟩,
⟨(123/400),(287/800),cell1708⟩,
⟨(287/800),(41/100),cell1709⟩,
⟨(41/100),(87/200),cell1710⟩,
⟨(87/200),(179/400),cell1711⟩,
⟨(179/400),(23/50),cell1712⟩,
⟨(23/50),(47/100),cell1713⟩,
⟨(47/100),(12/25),cell1714⟩,
⟨(12/25),(97/200),cell1715⟩,
⟨(97/200),(49/100),cell1716⟩,
⟨(49/100),(99/200),cell1717⟩,
⟨(99/200),(1/2),cell1718⟩,
⟨(1/2),(81/160),cell1719⟩,
⟨(81/160),(41/80),cell1720⟩,
⟨(41/80),(83/160),cell1721⟩,
⟨(83/160),(21/40),cell1722⟩,
⟨(21/40),(17/32),cell1723⟩,
⟨(17/32),(43/80),cell1724⟩,
⟨(43/80),(87/160),cell1725⟩,
⟨(87/160),(11/20),cell1726⟩,
⟨(11/20),(89/160),cell1727⟩,
⟨(89/160),(9/16),cell1728⟩,
⟨(9/16),(23/40),cell1729⟩,
⟨(23/40),(47/80),cell1730⟩,
⟨(47/80),(3/5),cell1731⟩,
⟨(3/5),(31/50),cell1732⟩,
⟨(31/50),(16/25),cell1733⟩,
⟨(16/25),(17/25),cell1734⟩,
⟨(17/25),(4/5),cell1735⟩,
⟨(4/5),(1/1),cell1736⟩]⟩
theorem band065_valid : ∀c∈band065.value,c.value.Valid := by
  simp only [band065, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1704_valid,cell1705_valid,cell1706_valid,cell1707_valid,cell1708_valid,cell1709_valid,cell1710_valid,cell1711_valid,cell1712_valid,cell1713_valid,cell1714_valid,cell1715_valid,cell1716_valid,cell1717_valid,cell1718_valid,cell1719_valid,cell1720_valid,cell1721_valid,cell1722_valid,cell1723_valid,cell1724_valid,cell1725_valid,cell1726_valid,cell1727_valid,cell1728_valid,cell1729_valid,cell1730_valid,cell1731_valid,cell1732_valid,cell1733_valid,cell1734_valid,cell1735_valid,cell1736_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

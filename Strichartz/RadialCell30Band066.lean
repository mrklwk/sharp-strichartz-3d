module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch173
import all Strichartz.RadialCell30Batch173
public import Strichartz.RadialCell30Batch174
import all Strichartz.RadialCell30Batch174
public import Strichartz.RadialCell30Batch175
import all Strichartz.RadialCell30Batch175
public import Strichartz.RadialCell30Batch176
import all Strichartz.RadialCell30Batch176
public import Strichartz.RadialCell30Batch177
import all Strichartz.RadialCell30Batch177

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band066 : CellBand := ⟨(12/25),(121/250),[
⟨(0/1),(41/800),cell1737⟩,
⟨(41/800),(41/400),cell1738⟩,
⟨(41/400),(41/200),cell1739⟩,
⟨(41/200),(123/400),cell1740⟩,
⟨(123/400),(287/800),cell1741⟩,
⟨(287/800),(41/100),cell1742⟩,
⟨(41/100),(87/200),cell1743⟩,
⟨(87/200),(179/400),cell1744⟩,
⟨(179/400),(23/50),cell1745⟩,
⟨(23/50),(47/100),cell1746⟩,
⟨(47/100),(12/25),cell1747⟩,
⟨(12/25),(97/200),cell1748⟩,
⟨(97/200),(49/100),cell1749⟩,
⟨(49/100),(99/200),cell1750⟩,
⟨(99/200),(1/2),cell1751⟩,
⟨(1/2),(81/160),cell1752⟩,
⟨(81/160),(41/80),cell1753⟩,
⟨(41/80),(83/160),cell1754⟩,
⟨(83/160),(21/40),cell1755⟩,
⟨(21/40),(17/32),cell1756⟩,
⟨(17/32),(43/80),cell1757⟩,
⟨(43/80),(87/160),cell1758⟩,
⟨(87/160),(54687/100000),cell1759⟩,
⟨(54687/100000),(11/20),cell1760⟩,
⟨(11/20),(89/160),cell1761⟩,
⟨(89/160),(9/16),cell1762⟩,
⟨(9/16),(23/40),cell1763⟩,
⟨(23/40),(47/80),cell1764⟩,
⟨(47/80),(3/5),cell1765⟩,
⟨(3/5),(31/50),cell1766⟩,
⟨(31/50),(16/25),cell1767⟩,
⟨(16/25),(17/25),cell1768⟩,
⟨(17/25),(4/5),cell1769⟩,
⟨(4/5),(1/1),cell1770⟩]⟩
theorem band066_valid : ∀c∈band066.value,c.value.Valid := by
  simp only [band066, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1737_valid,cell1738_valid,cell1739_valid,cell1740_valid,cell1741_valid,cell1742_valid,cell1743_valid,cell1744_valid,cell1745_valid,cell1746_valid,cell1747_valid,cell1748_valid,cell1749_valid,cell1750_valid,cell1751_valid,cell1752_valid,cell1753_valid,cell1754_valid,cell1755_valid,cell1756_valid,cell1757_valid,cell1758_valid,cell1759_valid,cell1760_valid,cell1761_valid,cell1762_valid,cell1763_valid,cell1764_valid,cell1765_valid,cell1766_valid,cell1767_valid,cell1768_valid,cell1769_valid,cell1770_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

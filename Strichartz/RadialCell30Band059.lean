module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch152
import all Strichartz.RadialCell30Batch152
public import Strichartz.RadialCell30Batch153
import all Strichartz.RadialCell30Batch153
public import Strichartz.RadialCell30Batch154
import all Strichartz.RadialCell30Batch154
public import Strichartz.RadialCell30Batch155
import all Strichartz.RadialCell30Batch155

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band059 : CellBand := ⟨(113/250),(57/125),[
⟨(0/1),(41/400),cell1524⟩,
⟨(41/400),(41/200),cell1525⟩,
⟨(41/200),(123/400),cell1526⟩,
⟨(123/400),(287/800),cell1527⟩,
⟨(287/800),(41/100),cell1528⟩,
⟨(41/100),(87/200),cell1529⟩,
⟨(87/200),(179/400),cell1530⟩,
⟨(179/400),(23/50),cell1531⟩,
⟨(23/50),(47/100),cell1532⟩,
⟨(47/100),(12/25),cell1533⟩,
⟨(12/25),(49/100),cell1534⟩,
⟨(49/100),(99/200),cell1535⟩,
⟨(99/200),(1/2),cell1536⟩,
⟨(1/2),(81/160),cell1537⟩,
⟨(81/160),(41/80),cell1538⟩,
⟨(41/80),(83/160),cell1539⟩,
⟨(83/160),(21/40),cell1540⟩,
⟨(21/40),(17/32),cell1541⟩,
⟨(17/32),(43/80),cell1542⟩,
⟨(43/80),(87/160),cell1543⟩,
⟨(87/160),(11/20),cell1544⟩,
⟨(11/20),(9/16),cell1545⟩,
⟨(9/16),(23/40),cell1546⟩,
⟨(23/40),(47/80),cell1547⟩,
⟨(47/80),(3/5),cell1548⟩,
⟨(3/5),(31/50),cell1549⟩,
⟨(31/50),(16/25),cell1550⟩,
⟨(16/25),(17/25),cell1551⟩,
⟨(17/25),(4/5),cell1552⟩,
⟨(4/5),(1/1),cell1553⟩]⟩
theorem band059_valid : ∀c∈band059.value,c.value.Valid := by
  simp only [band059, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1524_valid,cell1525_valid,cell1526_valid,cell1527_valid,cell1528_valid,cell1529_valid,cell1530_valid,cell1531_valid,cell1532_valid,cell1533_valid,cell1534_valid,cell1535_valid,cell1536_valid,cell1537_valid,cell1538_valid,cell1539_valid,cell1540_valid,cell1541_valid,cell1542_valid,cell1543_valid,cell1544_valid,cell1545_valid,cell1546_valid,cell1547_valid,cell1548_valid,cell1549_valid,cell1550_valid,cell1551_valid,cell1552_valid,cell1553_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

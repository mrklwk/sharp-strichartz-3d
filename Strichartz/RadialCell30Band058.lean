module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch149
import all Strichartz.RadialCell30Batch149
public import Strichartz.RadialCell30Batch150
import all Strichartz.RadialCell30Batch150
public import Strichartz.RadialCell30Batch151
import all Strichartz.RadialCell30Batch151
public import Strichartz.RadialCell30Batch152
import all Strichartz.RadialCell30Batch152

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band058 : CellBand := ⟨(56/125),(113/250),[
⟨(0/1),(41/400),cell1494⟩,
⟨(41/400),(41/200),cell1495⟩,
⟨(41/200),(123/400),cell1496⟩,
⟨(123/400),(287/800),cell1497⟩,
⟨(287/800),(41/100),cell1498⟩,
⟨(41/100),(87/200),cell1499⟩,
⟨(87/200),(179/400),cell1500⟩,
⟨(179/400),(23/50),cell1501⟩,
⟨(23/50),(47/100),cell1502⟩,
⟨(47/100),(12/25),cell1503⟩,
⟨(12/25),(49/100),cell1504⟩,
⟨(49/100),(99/200),cell1505⟩,
⟨(99/200),(1/2),cell1506⟩,
⟨(1/2),(81/160),cell1507⟩,
⟨(81/160),(41/80),cell1508⟩,
⟨(41/80),(83/160),cell1509⟩,
⟨(83/160),(21/40),cell1510⟩,
⟨(21/40),(17/32),cell1511⟩,
⟨(17/32),(43/80),cell1512⟩,
⟨(43/80),(87/160),cell1513⟩,
⟨(87/160),(11/20),cell1514⟩,
⟨(11/20),(9/16),cell1515⟩,
⟨(9/16),(23/40),cell1516⟩,
⟨(23/40),(47/80),cell1517⟩,
⟨(47/80),(3/5),cell1518⟩,
⟨(3/5),(31/50),cell1519⟩,
⟨(31/50),(16/25),cell1520⟩,
⟨(16/25),(17/25),cell1521⟩,
⟨(17/25),(4/5),cell1522⟩,
⟨(4/5),(1/1),cell1523⟩]⟩
theorem band058_valid : ∀c∈band058.value,c.value.Valid := by
  simp only [band058, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1494_valid,cell1495_valid,cell1496_valid,cell1497_valid,cell1498_valid,cell1499_valid,cell1500_valid,cell1501_valid,cell1502_valid,cell1503_valid,cell1504_valid,cell1505_valid,cell1506_valid,cell1507_valid,cell1508_valid,cell1509_valid,cell1510_valid,cell1511_valid,cell1512_valid,cell1513_valid,cell1514_valid,cell1515_valid,cell1516_valid,cell1517_valid,cell1518_valid,cell1519_valid,cell1520_valid,cell1521_valid,cell1522_valid,cell1523_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

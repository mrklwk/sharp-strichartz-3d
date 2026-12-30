module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch143
import all Strichartz.RadialCell30Batch143
public import Strichartz.RadialCell30Batch144
import all Strichartz.RadialCell30Batch144
public import Strichartz.RadialCell30Batch145
import all Strichartz.RadialCell30Batch145
public import Strichartz.RadialCell30Batch146
import all Strichartz.RadialCell30Batch146

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band056 : CellBand := ⟨(11/25),(111/250),[
⟨(0/1),(41/200),cell1433⟩,
⟨(41/200),(123/400),cell1434⟩,
⟨(123/400),(287/800),cell1435⟩,
⟨(287/800),(41/100),cell1436⟩,
⟨(41/100),(87/200),cell1437⟩,
⟨(87/200),(179/400),cell1438⟩,
⟨(179/400),(23/50),cell1439⟩,
⟨(23/50),(47/100),cell1440⟩,
⟨(47/100),(12/25),cell1441⟩,
⟨(12/25),(49/100),cell1442⟩,
⟨(49/100),(99/200),cell1443⟩,
⟨(99/200),(1/2),cell1444⟩,
⟨(1/2),(81/160),cell1445⟩,
⟨(81/160),(41/80),cell1446⟩,
⟨(41/80),(83/160),cell1447⟩,
⟨(83/160),(21/40),cell1448⟩,
⟨(21/40),(17/32),cell1449⟩,
⟨(17/32),(43/80),cell1450⟩,
⟨(43/80),(87/160),cell1451⟩,
⟨(87/160),(11/20),cell1452⟩,
⟨(11/20),(89/160),cell1453⟩,
⟨(89/160),(9/16),cell1454⟩,
⟨(9/16),(23/40),cell1455⟩,
⟨(23/40),(47/80),cell1456⟩,
⟨(47/80),(3/5),cell1457⟩,
⟨(3/5),(31/50),cell1458⟩,
⟨(31/50),(16/25),cell1459⟩,
⟨(16/25),(33/50),cell1460⟩,
⟨(33/50),(17/25),cell1461⟩,
⟨(17/25),(4/5),cell1462⟩,
⟨(4/5),(1/1),cell1463⟩]⟩
theorem band056_valid : ∀c∈band056.value,c.value.Valid := by
  simp only [band056, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1433_valid,cell1434_valid,cell1435_valid,cell1436_valid,cell1437_valid,cell1438_valid,cell1439_valid,cell1440_valid,cell1441_valid,cell1442_valid,cell1443_valid,cell1444_valid,cell1445_valid,cell1446_valid,cell1447_valid,cell1448_valid,cell1449_valid,cell1450_valid,cell1451_valid,cell1452_valid,cell1453_valid,cell1454_valid,cell1455_valid,cell1456_valid,cell1457_valid,cell1458_valid,cell1459_valid,cell1460_valid,cell1461_valid,cell1462_valid,cell1463_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

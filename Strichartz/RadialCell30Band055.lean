module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch140
import all Strichartz.RadialCell30Batch140
public import Strichartz.RadialCell30Batch141
import all Strichartz.RadialCell30Batch141
public import Strichartz.RadialCell30Batch142
import all Strichartz.RadialCell30Batch142
public import Strichartz.RadialCell30Batch143
import all Strichartz.RadialCell30Batch143

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band055 : CellBand := ⟨(109/250),(11/25),[
⟨(0/1),(41/200),cell1402⟩,
⟨(41/200),(123/400),cell1403⟩,
⟨(123/400),(287/800),cell1404⟩,
⟨(287/800),(41/100),cell1405⟩,
⟨(41/100),(87/200),cell1406⟩,
⟨(87/200),(179/400),cell1407⟩,
⟨(179/400),(23/50),cell1408⟩,
⟨(23/50),(47/100),cell1409⟩,
⟨(47/100),(12/25),cell1410⟩,
⟨(12/25),(49/100),cell1411⟩,
⟨(49/100),(99/200),cell1412⟩,
⟨(99/200),(1/2),cell1413⟩,
⟨(1/2),(81/160),cell1414⟩,
⟨(81/160),(41/80),cell1415⟩,
⟨(41/80),(83/160),cell1416⟩,
⟨(83/160),(21/40),cell1417⟩,
⟨(21/40),(17/32),cell1418⟩,
⟨(17/32),(43/80),cell1419⟩,
⟨(43/80),(87/160),cell1420⟩,
⟨(87/160),(11/20),cell1421⟩,
⟨(11/20),(89/160),cell1422⟩,
⟨(89/160),(9/16),cell1423⟩,
⟨(9/16),(23/40),cell1424⟩,
⟨(23/40),(47/80),cell1425⟩,
⟨(47/80),(3/5),cell1426⟩,
⟨(3/5),(31/50),cell1427⟩,
⟨(31/50),(16/25),cell1428⟩,
⟨(16/25),(33/50),cell1429⟩,
⟨(33/50),(17/25),cell1430⟩,
⟨(17/25),(4/5),cell1431⟩,
⟨(4/5),(1/1),cell1432⟩]⟩
theorem band055_valid : ∀c∈band055.value,c.value.Valid := by
  simp only [band055, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1402_valid,cell1403_valid,cell1404_valid,cell1405_valid,cell1406_valid,cell1407_valid,cell1408_valid,cell1409_valid,cell1410_valid,cell1411_valid,cell1412_valid,cell1413_valid,cell1414_valid,cell1415_valid,cell1416_valid,cell1417_valid,cell1418_valid,cell1419_valid,cell1420_valid,cell1421_valid,cell1422_valid,cell1423_valid,cell1424_valid,cell1425_valid,cell1426_valid,cell1427_valid,cell1428_valid,cell1429_valid,cell1430_valid,cell1431_valid,cell1432_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

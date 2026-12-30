module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch137
import all Strichartz.RadialCell30Batch137
public import Strichartz.RadialCell30Batch138
import all Strichartz.RadialCell30Batch138
public import Strichartz.RadialCell30Batch139
import all Strichartz.RadialCell30Batch139
public import Strichartz.RadialCell30Batch140
import all Strichartz.RadialCell30Batch140

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band054 : CellBand := ⟨(54/125),(109/250),[
⟨(0/1),(41/200),cell1370⟩,
⟨(41/200),(123/400),cell1371⟩,
⟨(123/400),(287/800),cell1372⟩,
⟨(287/800),(41/100),cell1373⟩,
⟨(41/100),(87/200),cell1374⟩,
⟨(87/200),(179/400),cell1375⟩,
⟨(179/400),(23/50),cell1376⟩,
⟨(23/50),(47/100),cell1377⟩,
⟨(47/100),(12/25),cell1378⟩,
⟨(12/25),(49/100),cell1379⟩,
⟨(49/100),(99/200),cell1380⟩,
⟨(99/200),(1/2),cell1381⟩,
⟨(1/2),(81/160),cell1382⟩,
⟨(81/160),(41/80),cell1383⟩,
⟨(41/80),(83/160),cell1384⟩,
⟨(83/160),(21/40),cell1385⟩,
⟨(21/40),(17/32),cell1386⟩,
⟨(17/32),(43/80),cell1387⟩,
⟨(43/80),(87/160),cell1388⟩,
⟨(87/160),(11/20),cell1389⟩,
⟨(11/20),(89/160),cell1390⟩,
⟨(89/160),(9/16),cell1391⟩,
⟨(9/16),(91/160),cell1392⟩,
⟨(91/160),(23/40),cell1393⟩,
⟨(23/40),(47/80),cell1394⟩,
⟨(47/80),(3/5),cell1395⟩,
⟨(3/5),(31/50),cell1396⟩,
⟨(31/50),(16/25),cell1397⟩,
⟨(16/25),(33/50),cell1398⟩,
⟨(33/50),(17/25),cell1399⟩,
⟨(17/25),(4/5),cell1400⟩,
⟨(4/5),(1/1),cell1401⟩]⟩
theorem band054_valid : ∀c∈band054.value,c.value.Valid := by
  simp only [band054, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1370_valid,cell1371_valid,cell1372_valid,cell1373_valid,cell1374_valid,cell1375_valid,cell1376_valid,cell1377_valid,cell1378_valid,cell1379_valid,cell1380_valid,cell1381_valid,cell1382_valid,cell1383_valid,cell1384_valid,cell1385_valid,cell1386_valid,cell1387_valid,cell1388_valid,cell1389_valid,cell1390_valid,cell1391_valid,cell1392_valid,cell1393_valid,cell1394_valid,cell1395_valid,cell1396_valid,cell1397_valid,cell1398_valid,cell1399_valid,cell1400_valid,cell1401_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

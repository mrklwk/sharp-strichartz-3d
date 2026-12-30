module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch129
import all Strichartz.RadialCell30Batch129
public import Strichartz.RadialCell30Batch130
import all Strichartz.RadialCell30Batch130
public import Strichartz.RadialCell30Batch131
import all Strichartz.RadialCell30Batch131
public import Strichartz.RadialCell30Batch132
import all Strichartz.RadialCell30Batch132
public import Strichartz.RadialCell30Batch133
import all Strichartz.RadialCell30Batch133

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band052 : CellBand := ⟨(53/125),(107/250),[
⟨(0/1),(41/200),cell1294⟩,
⟨(41/200),(123/400),cell1295⟩,
⟨(123/400),(287/800),cell1296⟩,
⟨(287/800),(41/100),cell1297⟩,
⟨(41/100),(87/200),cell1298⟩,
⟨(87/200),(179/400),cell1299⟩,
⟨(179/400),(23/50),cell1300⟩,
⟨(23/50),(47/100),cell1301⟩,
⟨(47/100),(12/25),cell1302⟩,
⟨(12/25),(97/200),cell1303⟩,
⟨(97/200),(49/100),cell1304⟩,
⟨(49/100),(99/200),cell1305⟩,
⟨(99/200),(1/2),cell1306⟩,
⟨(1/2),(81/160),cell1307⟩,
⟨(81/160),(41/80),cell1308⟩,
⟨(41/80),(83/160),cell1309⟩,
⟨(83/160),(21/40),cell1310⟩,
⟨(21/40),(17/32),cell1311⟩,
⟨(17/32),(43/80),cell1312⟩,
⟨(43/80),(27031/50000),cell1313⟩,
⟨(27031/50000),(87/160),cell1314⟩,
⟨(87/160),(54687/100000),cell1315⟩,
⟨(54687/100000),(11/20),cell1316⟩,
⟨(11/20),(89/160),cell1317⟩,
⟨(89/160),(9/16),cell1318⟩,
⟨(9/16),(91/160),cell1319⟩,
⟨(91/160),(23/40),cell1320⟩,
⟨(23/40),(93/160),cell1321⟩,
⟨(93/160),(47/80),cell1322⟩,
⟨(47/80),(19/32),cell1323⟩,
⟨(19/32),(3/5),cell1324⟩,
⟨(3/5),(61/100),cell1325⟩,
⟨(61/100),(31/50),cell1326⟩,
⟨(31/50),(16/25),cell1327⟩,
⟨(16/25),(33/50),cell1328⟩,
⟨(33/50),(17/25),cell1329⟩,
⟨(17/25),(37/50),cell1330⟩,
⟨(37/50),(4/5),cell1331⟩,
⟨(4/5),(1/1),cell1332⟩]⟩
theorem band052_valid : ∀c∈band052.value,c.value.Valid := by
  simp only [band052, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1294_valid,cell1295_valid,cell1296_valid,cell1297_valid,cell1298_valid,cell1299_valid,cell1300_valid,cell1301_valid,cell1302_valid,cell1303_valid,cell1304_valid,cell1305_valid,cell1306_valid,cell1307_valid,cell1308_valid,cell1309_valid,cell1310_valid,cell1311_valid,cell1312_valid,cell1313_valid,cell1314_valid,cell1315_valid,cell1316_valid,cell1317_valid,cell1318_valid,cell1319_valid,cell1320_valid,cell1321_valid,cell1322_valid,cell1323_valid,cell1324_valid,cell1325_valid,cell1326_valid,cell1327_valid,cell1328_valid,cell1329_valid,cell1330_valid,cell1331_valid,cell1332_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

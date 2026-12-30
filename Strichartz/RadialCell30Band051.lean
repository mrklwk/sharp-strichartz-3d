module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch125
import all Strichartz.RadialCell30Batch125
public import Strichartz.RadialCell30Batch126
import all Strichartz.RadialCell30Batch126
public import Strichartz.RadialCell30Batch127
import all Strichartz.RadialCell30Batch127
public import Strichartz.RadialCell30Batch128
import all Strichartz.RadialCell30Batch128
public import Strichartz.RadialCell30Batch129
import all Strichartz.RadialCell30Batch129

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band051 : CellBand := ⟨(21/50),(53/125),[
⟨(0/1),(41/200),cell1252⟩,
⟨(41/200),(123/400),cell1253⟩,
⟨(123/400),(287/800),cell1254⟩,
⟨(287/800),(41/100),cell1255⟩,
⟨(41/100),(87/200),cell1256⟩,
⟨(87/200),(179/400),cell1257⟩,
⟨(179/400),(23/50),cell1258⟩,
⟨(23/50),(47/100),cell1259⟩,
⟨(47/100),(12/25),cell1260⟩,
⟨(12/25),(97/200),cell1261⟩,
⟨(97/200),(49/100),cell1262⟩,
⟨(49/100),(99/200),cell1263⟩,
⟨(99/200),(1/2),cell1264⟩,
⟨(1/2),(6289/12500),cell1265⟩,
⟨(6289/12500),(81/160),cell1266⟩,
⟨(81/160),(50937/100000),cell1267⟩,
⟨(50937/100000),(41/80),cell1268⟩,
⟨(41/80),(83/160),cell1269⟩,
⟨(83/160),(21/40),cell1270⟩,
⟨(21/40),(17/32),cell1271⟩,
⟨(17/32),(53437/100000),cell1272⟩,
⟨(53437/100000),(43/80),cell1273⟩,
⟨(43/80),(27031/50000),cell1274⟩,
⟨(27031/50000),(87/160),cell1275⟩,
⟨(87/160),(54687/100000),cell1276⟩,
⟨(54687/100000),(11/20),cell1277⟩,
⟨(11/20),(89/160),cell1278⟩,
⟨(89/160),(9/16),cell1279⟩,
⟨(9/16),(91/160),cell1280⟩,
⟨(91/160),(23/40),cell1281⟩,
⟨(23/40),(93/160),cell1282⟩,
⟨(93/160),(47/80),cell1283⟩,
⟨(47/80),(19/32),cell1284⟩,
⟨(19/32),(3/5),cell1285⟩,
⟨(3/5),(61/100),cell1286⟩,
⟨(61/100),(31/50),cell1287⟩,
⟨(31/50),(16/25),cell1288⟩,
⟨(16/25),(33/50),cell1289⟩,
⟨(33/50),(17/25),cell1290⟩,
⟨(17/25),(37/50),cell1291⟩,
⟨(37/50),(4/5),cell1292⟩,
⟨(4/5),(1/1),cell1293⟩]⟩
theorem band051_valid : ∀c∈band051.value,c.value.Valid := by
  simp only [band051, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1252_valid,cell1253_valid,cell1254_valid,cell1255_valid,cell1256_valid,cell1257_valid,cell1258_valid,cell1259_valid,cell1260_valid,cell1261_valid,cell1262_valid,cell1263_valid,cell1264_valid,cell1265_valid,cell1266_valid,cell1267_valid,cell1268_valid,cell1269_valid,cell1270_valid,cell1271_valid,cell1272_valid,cell1273_valid,cell1274_valid,cell1275_valid,cell1276_valid,cell1277_valid,cell1278_valid,cell1279_valid,cell1280_valid,cell1281_valid,cell1282_valid,cell1283_valid,cell1284_valid,cell1285_valid,cell1286_valid,cell1287_valid,cell1288_valid,cell1289_valid,cell1290_valid,cell1291_valid,cell1292_valid,cell1293_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

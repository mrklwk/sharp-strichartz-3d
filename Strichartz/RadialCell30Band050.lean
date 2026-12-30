module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch117
import all Strichartz.RadialCell30Batch117
public import Strichartz.RadialCell30Batch118
import all Strichartz.RadialCell30Batch118
public import Strichartz.RadialCell30Batch119
import all Strichartz.RadialCell30Batch119
public import Strichartz.RadialCell30Batch120
import all Strichartz.RadialCell30Batch120
public import Strichartz.RadialCell30Batch121
import all Strichartz.RadialCell30Batch121
public import Strichartz.RadialCell30Batch122
import all Strichartz.RadialCell30Batch122
public import Strichartz.RadialCell30Batch123
import all Strichartz.RadialCell30Batch123
public import Strichartz.RadialCell30Batch124
import all Strichartz.RadialCell30Batch124
public import Strichartz.RadialCell30Batch125
import all Strichartz.RadialCell30Batch125

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band050 : CellBand := ⟨(52/125),(21/50),[
⟨(0/1),(41/200),cell1178⟩,
⟨(41/200),(123/400),cell1179⟩,
⟨(123/400),(41/100),cell1180⟩,
⟨(41/100),(87/200),cell1181⟩,
⟨(87/200),(179/400),cell1182⟩,
⟨(179/400),(23/50),cell1183⟩,
⟨(23/50),(93/200),cell1184⟩,
⟨(93/200),(47/100),cell1185⟩,
⟨(47/100),(19/40),cell1186⟩,
⟨(19/40),(12/25),cell1187⟩,
⟨(12/25),(97/200),cell1188⟩,
⟨(97/200),(49/100),cell1189⟩,
⟨(49/100),(197/400),cell1190⟩,
⟨(197/400),(99/200),cell1191⟩,
⟨(99/200),(199/400),cell1192⟩,
⟨(199/400),(1/2),cell1193⟩,
⟨(1/2),(12539/25000),cell1194⟩,
⟨(12539/25000),(6289/12500),cell1195⟩,
⟨(6289/12500),(12617/25000),cell1196⟩,
⟨(12617/25000),(81/160),cell1197⟩,
⟨(81/160),(50781/100000),cell1198⟩,
⟨(50781/100000),(50937/100000),cell1199⟩,
⟨(50937/100000),(51093/100000),cell1200⟩,
⟨(51093/100000),(41/80),cell1201⟩,
⟨(41/80),(25781/50000),cell1202⟩,
⟨(25781/50000),(83/160),cell1203⟩,
⟨(83/160),(52187/100000),cell1204⟩,
⟨(52187/100000),(21/40),cell1205⟩,
⟨(21/40),(13203/25000),cell1206⟩,
⟨(13203/25000),(17/32),cell1207⟩,
⟨(17/32),(53281/100000),cell1208⟩,
⟨(53281/100000),(53437/100000),cell1209⟩,
⟨(53437/100000),(53593/100000),cell1210⟩,
⟨(53593/100000),(43/80),cell1211⟩,
⟨(43/80),(26953/50000),cell1212⟩,
⟨(26953/50000),(27031/50000),cell1213⟩,
⟨(27031/50000),(27109/50000),cell1214⟩,
⟨(27109/50000),(87/160),cell1215⟩,
⟨(87/160),(54453/100000),cell1216⟩,
⟨(54453/100000),(54531/100000),cell1217⟩,
⟨(54531/100000),(54609/100000),cell1218⟩,
⟨(54609/100000),(54687/100000),cell1219⟩,
⟨(54687/100000),(10953/20000),cell1220⟩,
⟨(10953/20000),(54843/100000),cell1221⟩,
⟨(54843/100000),(54921/100000),cell1222⟩,
⟨(54921/100000),(11/20),cell1223⟩,
⟨(11/20),(13789/25000),cell1224⟩,
⟨(13789/25000),(3457/6250),cell1225⟩,
⟨(3457/6250),(13867/25000),cell1226⟩,
⟨(13867/25000),(89/160),cell1227⟩,
⟨(89/160),(55937/100000),cell1228⟩,
⟨(55937/100000),(9/16),cell1229⟩,
⟨(9/16),(28281/50000),cell1230⟩,
⟨(28281/50000),(91/160),cell1231⟩,
⟨(91/160),(57187/100000),cell1232⟩,
⟨(57187/100000),(23/40),cell1233⟩,
⟨(23/40),(14453/25000),cell1234⟩,
⟨(14453/25000),(93/160),cell1235⟩,
⟨(93/160),(58437/100000),cell1236⟩,
⟨(58437/100000),(47/80),cell1237⟩,
⟨(47/80),(29531/50000),cell1238⟩,
⟨(29531/50000),(19/32),cell1239⟩,
⟨(19/32),(59687/100000),cell1240⟩,
⟨(59687/100000),(3/5),cell1241⟩,
⟨(3/5),(121/200),cell1242⟩,
⟨(121/200),(61/100),cell1243⟩,
⟨(61/100),(31/50),cell1244⟩,
⟨(31/50),(63/100),cell1245⟩,
⟨(63/100),(16/25),cell1246⟩,
⟨(16/25),(33/50),cell1247⟩,
⟨(33/50),(17/25),cell1248⟩,
⟨(17/25),(37/50),cell1249⟩,
⟨(37/50),(4/5),cell1250⟩,
⟨(4/5),(1/1),cell1251⟩]⟩
theorem band050_valid : ∀c∈band050.value,c.value.Valid := by
  simp only [band050, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1178_valid,cell1179_valid,cell1180_valid,cell1181_valid,cell1182_valid,cell1183_valid,cell1184_valid,cell1185_valid,cell1186_valid,cell1187_valid,cell1188_valid,cell1189_valid,cell1190_valid,cell1191_valid,cell1192_valid,cell1193_valid,cell1194_valid,cell1195_valid,cell1196_valid,cell1197_valid,cell1198_valid,cell1199_valid,cell1200_valid,cell1201_valid,cell1202_valid,cell1203_valid,cell1204_valid,cell1205_valid,cell1206_valid,cell1207_valid,cell1208_valid,cell1209_valid,cell1210_valid,cell1211_valid,cell1212_valid,cell1213_valid,cell1214_valid,cell1215_valid,cell1216_valid,cell1217_valid,cell1218_valid,cell1219_valid,cell1220_valid,cell1221_valid,cell1222_valid,cell1223_valid,cell1224_valid,cell1225_valid,cell1226_valid,cell1227_valid,cell1228_valid,cell1229_valid,cell1230_valid,cell1231_valid,cell1232_valid,cell1233_valid,cell1234_valid,cell1235_valid,cell1236_valid,cell1237_valid,cell1238_valid,cell1239_valid,cell1240_valid,cell1241_valid,cell1242_valid,cell1243_valid,cell1244_valid,cell1245_valid,cell1246_valid,cell1247_valid,cell1248_valid,cell1249_valid,cell1250_valid,cell1251_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch110
import all Strichartz.RadialCell30Batch110
public import Strichartz.RadialCell30Batch111
import all Strichartz.RadialCell30Batch111
public import Strichartz.RadialCell30Batch112
import all Strichartz.RadialCell30Batch112
public import Strichartz.RadialCell30Batch113
import all Strichartz.RadialCell30Batch113
public import Strichartz.RadialCell30Batch114
import all Strichartz.RadialCell30Batch114
public import Strichartz.RadialCell30Batch115
import all Strichartz.RadialCell30Batch115
public import Strichartz.RadialCell30Batch116
import all Strichartz.RadialCell30Batch116
public import Strichartz.RadialCell30Batch117
import all Strichartz.RadialCell30Batch117

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band049 : CellBand := ⟨(103/250),(52/125),[
⟨(0/1),(41/200),cell1108⟩,
⟨(41/200),(123/400),cell1109⟩,
⟨(123/400),(41/100),cell1110⟩,
⟨(41/100),(87/200),cell1111⟩,
⟨(87/200),(179/400),cell1112⟩,
⟨(179/400),(23/50),cell1113⟩,
⟨(23/50),(93/200),cell1114⟩,
⟨(93/200),(47/100),cell1115⟩,
⟨(47/100),(19/40),cell1116⟩,
⟨(19/40),(12/25),cell1117⟩,
⟨(12/25),(97/200),cell1118⟩,
⟨(97/200),(49/100),cell1119⟩,
⟨(49/100),(197/400),cell1120⟩,
⟨(197/400),(99/200),cell1121⟩,
⟨(99/200),(199/400),cell1122⟩,
⟨(199/400),(1/2),cell1123⟩,
⟨(1/2),(12539/25000),cell1124⟩,
⟨(12539/25000),(6289/12500),cell1125⟩,
⟨(6289/12500),(12617/25000),cell1126⟩,
⟨(12617/25000),(81/160),cell1127⟩,
⟨(81/160),(50781/100000),cell1128⟩,
⟨(50781/100000),(50937/100000),cell1129⟩,
⟨(50937/100000),(41/80),cell1130⟩,
⟨(41/80),(25781/50000),cell1131⟩,
⟨(25781/50000),(83/160),cell1132⟩,
⟨(83/160),(52187/100000),cell1133⟩,
⟨(52187/100000),(21/40),cell1134⟩,
⟨(21/40),(13203/25000),cell1135⟩,
⟨(13203/25000),(17/32),cell1136⟩,
⟨(17/32),(53437/100000),cell1137⟩,
⟨(53437/100000),(53593/100000),cell1138⟩,
⟨(53593/100000),(43/80),cell1139⟩,
⟨(43/80),(26953/50000),cell1140⟩,
⟨(26953/50000),(27031/50000),cell1141⟩,
⟨(27031/50000),(27109/50000),cell1142⟩,
⟨(27109/50000),(87/160),cell1143⟩,
⟨(87/160),(54531/100000),cell1144⟩,
⟨(54531/100000),(54609/100000),cell1145⟩,
⟨(54609/100000),(54687/100000),cell1146⟩,
⟨(54687/100000),(10953/20000),cell1147⟩,
⟨(10953/20000),(54843/100000),cell1148⟩,
⟨(54843/100000),(54921/100000),cell1149⟩,
⟨(54921/100000),(11/20),cell1150⟩,
⟨(11/20),(13789/25000),cell1151⟩,
⟨(13789/25000),(3457/6250),cell1152⟩,
⟨(3457/6250),(13867/25000),cell1153⟩,
⟨(13867/25000),(89/160),cell1154⟩,
⟨(89/160),(55937/100000),cell1155⟩,
⟨(55937/100000),(9/16),cell1156⟩,
⟨(9/16),(28281/50000),cell1157⟩,
⟨(28281/50000),(91/160),cell1158⟩,
⟨(91/160),(57187/100000),cell1159⟩,
⟨(57187/100000),(23/40),cell1160⟩,
⟨(23/40),(14453/25000),cell1161⟩,
⟨(14453/25000),(93/160),cell1162⟩,
⟨(93/160),(47/80),cell1163⟩,
⟨(47/80),(29531/50000),cell1164⟩,
⟨(29531/50000),(19/32),cell1165⟩,
⟨(19/32),(59687/100000),cell1166⟩,
⟨(59687/100000),(3/5),cell1167⟩,
⟨(3/5),(121/200),cell1168⟩,
⟨(121/200),(61/100),cell1169⟩,
⟨(61/100),(31/50),cell1170⟩,
⟨(31/50),(63/100),cell1171⟩,
⟨(63/100),(16/25),cell1172⟩,
⟨(16/25),(33/50),cell1173⟩,
⟨(33/50),(17/25),cell1174⟩,
⟨(17/25),(37/50),cell1175⟩,
⟨(37/50),(4/5),cell1176⟩,
⟨(4/5),(1/1),cell1177⟩]⟩
theorem band049_valid : ∀c∈band049.value,c.value.Valid := by
  simp only [band049, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1108_valid,cell1109_valid,cell1110_valid,cell1111_valid,cell1112_valid,cell1113_valid,cell1114_valid,cell1115_valid,cell1116_valid,cell1117_valid,cell1118_valid,cell1119_valid,cell1120_valid,cell1121_valid,cell1122_valid,cell1123_valid,cell1124_valid,cell1125_valid,cell1126_valid,cell1127_valid,cell1128_valid,cell1129_valid,cell1130_valid,cell1131_valid,cell1132_valid,cell1133_valid,cell1134_valid,cell1135_valid,cell1136_valid,cell1137_valid,cell1138_valid,cell1139_valid,cell1140_valid,cell1141_valid,cell1142_valid,cell1143_valid,cell1144_valid,cell1145_valid,cell1146_valid,cell1147_valid,cell1148_valid,cell1149_valid,cell1150_valid,cell1151_valid,cell1152_valid,cell1153_valid,cell1154_valid,cell1155_valid,cell1156_valid,cell1157_valid,cell1158_valid,cell1159_valid,cell1160_valid,cell1161_valid,cell1162_valid,cell1163_valid,cell1164_valid,cell1165_valid,cell1166_valid,cell1167_valid,cell1168_valid,cell1169_valid,cell1170_valid,cell1171_valid,cell1172_valid,cell1173_valid,cell1174_valid,cell1175_valid,cell1176_valid,cell1177_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

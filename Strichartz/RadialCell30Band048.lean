module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch104
import all Strichartz.RadialCell30Batch104
public import Strichartz.RadialCell30Batch105
import all Strichartz.RadialCell30Batch105
public import Strichartz.RadialCell30Batch106
import all Strichartz.RadialCell30Batch106
public import Strichartz.RadialCell30Batch107
import all Strichartz.RadialCell30Batch107
public import Strichartz.RadialCell30Batch108
import all Strichartz.RadialCell30Batch108
public import Strichartz.RadialCell30Batch109
import all Strichartz.RadialCell30Batch109
public import Strichartz.RadialCell30Batch110
import all Strichartz.RadialCell30Batch110

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band048 : CellBand := ⟨(51/125),(103/250),[
⟨(0/1),(41/200),cell1047⟩,
⟨(41/200),(123/400),cell1048⟩,
⟨(123/400),(41/100),cell1049⟩,
⟨(41/100),(87/200),cell1050⟩,
⟨(87/200),(179/400),cell1051⟩,
⟨(179/400),(23/50),cell1052⟩,
⟨(23/50),(47/100),cell1053⟩,
⟨(47/100),(19/40),cell1054⟩,
⟨(19/40),(12/25),cell1055⟩,
⟨(12/25),(97/200),cell1056⟩,
⟨(97/200),(49/100),cell1057⟩,
⟨(49/100),(99/200),cell1058⟩,
⟨(99/200),(199/400),cell1059⟩,
⟨(199/400),(1/2),cell1060⟩,
⟨(1/2),(12539/25000),cell1061⟩,
⟨(12539/25000),(6289/12500),cell1062⟩,
⟨(6289/12500),(12617/25000),cell1063⟩,
⟨(12617/25000),(81/160),cell1064⟩,
⟨(81/160),(50937/100000),cell1065⟩,
⟨(50937/100000),(41/80),cell1066⟩,
⟨(41/80),(25781/50000),cell1067⟩,
⟨(25781/50000),(83/160),cell1068⟩,
⟨(83/160),(52187/100000),cell1069⟩,
⟨(52187/100000),(21/40),cell1070⟩,
⟨(21/40),(13203/25000),cell1071⟩,
⟨(13203/25000),(17/32),cell1072⟩,
⟨(17/32),(53437/100000),cell1073⟩,
⟨(53437/100000),(53593/100000),cell1074⟩,
⟨(53593/100000),(43/80),cell1075⟩,
⟨(43/80),(26953/50000),cell1076⟩,
⟨(26953/50000),(27031/50000),cell1077⟩,
⟨(27031/50000),(27109/50000),cell1078⟩,
⟨(27109/50000),(87/160),cell1079⟩,
⟨(87/160),(54531/100000),cell1080⟩,
⟨(54531/100000),(54687/100000),cell1081⟩,
⟨(54687/100000),(54843/100000),cell1082⟩,
⟨(54843/100000),(54921/100000),cell1083⟩,
⟨(54921/100000),(11/20),cell1084⟩,
⟨(11/20),(13789/25000),cell1085⟩,
⟨(13789/25000),(3457/6250),cell1086⟩,
⟨(3457/6250),(89/160),cell1087⟩,
⟨(89/160),(55937/100000),cell1088⟩,
⟨(55937/100000),(9/16),cell1089⟩,
⟨(9/16),(28281/50000),cell1090⟩,
⟨(28281/50000),(91/160),cell1091⟩,
⟨(91/160),(57187/100000),cell1092⟩,
⟨(57187/100000),(23/40),cell1093⟩,
⟨(23/40),(93/160),cell1094⟩,
⟨(93/160),(47/80),cell1095⟩,
⟨(47/80),(19/32),cell1096⟩,
⟨(19/32),(59687/100000),cell1097⟩,
⟨(59687/100000),(3/5),cell1098⟩,
⟨(3/5),(121/200),cell1099⟩,
⟨(121/200),(61/100),cell1100⟩,
⟨(61/100),(31/50),cell1101⟩,
⟨(31/50),(16/25),cell1102⟩,
⟨(16/25),(33/50),cell1103⟩,
⟨(33/50),(17/25),cell1104⟩,
⟨(17/25),(37/50),cell1105⟩,
⟨(37/50),(4/5),cell1106⟩,
⟨(4/5),(1/1),cell1107⟩]⟩
theorem band048_valid : ∀c∈band048.value,c.value.Valid := by
  simp only [band048, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1047_valid,cell1048_valid,cell1049_valid,cell1050_valid,cell1051_valid,cell1052_valid,cell1053_valid,cell1054_valid,cell1055_valid,cell1056_valid,cell1057_valid,cell1058_valid,cell1059_valid,cell1060_valid,cell1061_valid,cell1062_valid,cell1063_valid,cell1064_valid,cell1065_valid,cell1066_valid,cell1067_valid,cell1068_valid,cell1069_valid,cell1070_valid,cell1071_valid,cell1072_valid,cell1073_valid,cell1074_valid,cell1075_valid,cell1076_valid,cell1077_valid,cell1078_valid,cell1079_valid,cell1080_valid,cell1081_valid,cell1082_valid,cell1083_valid,cell1084_valid,cell1085_valid,cell1086_valid,cell1087_valid,cell1088_valid,cell1089_valid,cell1090_valid,cell1091_valid,cell1092_valid,cell1093_valid,cell1094_valid,cell1095_valid,cell1096_valid,cell1097_valid,cell1098_valid,cell1099_valid,cell1100_valid,cell1101_valid,cell1102_valid,cell1103_valid,cell1104_valid,cell1105_valid,cell1106_valid,cell1107_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

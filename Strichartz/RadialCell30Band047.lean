module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch099
import all Strichartz.RadialCell30Batch099
public import Strichartz.RadialCell30Batch100
import all Strichartz.RadialCell30Batch100
public import Strichartz.RadialCell30Batch101
import all Strichartz.RadialCell30Batch101
public import Strichartz.RadialCell30Batch102
import all Strichartz.RadialCell30Batch102
public import Strichartz.RadialCell30Batch103
import all Strichartz.RadialCell30Batch103
public import Strichartz.RadialCell30Batch104
import all Strichartz.RadialCell30Batch104

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band047 : CellBand := ⟨(101/250),(51/125),[
⟨(0/1),(41/200),cell0992⟩,
⟨(41/200),(41/100),cell0993⟩,
⟨(41/100),(87/200),cell0994⟩,
⟨(87/200),(179/400),cell0995⟩,
⟨(179/400),(23/50),cell0996⟩,
⟨(23/50),(47/100),cell0997⟩,
⟨(47/100),(19/40),cell0998⟩,
⟨(19/40),(12/25),cell0999⟩,
⟨(12/25),(97/200),cell1000⟩,
⟨(97/200),(49/100),cell1001⟩,
⟨(49/100),(99/200),cell1002⟩,
⟨(99/200),(199/400),cell1003⟩,
⟨(199/400),(1/2),cell1004⟩,
⟨(1/2),(12539/25000),cell1005⟩,
⟨(12539/25000),(6289/12500),cell1006⟩,
⟨(6289/12500),(81/160),cell1007⟩,
⟨(81/160),(50937/100000),cell1008⟩,
⟨(50937/100000),(41/80),cell1009⟩,
⟨(41/80),(25781/50000),cell1010⟩,
⟨(25781/50000),(83/160),cell1011⟩,
⟨(83/160),(52187/100000),cell1012⟩,
⟨(52187/100000),(21/40),cell1013⟩,
⟨(21/40),(13203/25000),cell1014⟩,
⟨(13203/25000),(17/32),cell1015⟩,
⟨(17/32),(53437/100000),cell1016⟩,
⟨(53437/100000),(43/80),cell1017⟩,
⟨(43/80),(26953/50000),cell1018⟩,
⟨(26953/50000),(27031/50000),cell1019⟩,
⟨(27031/50000),(27109/50000),cell1020⟩,
⟨(27109/50000),(87/160),cell1021⟩,
⟨(87/160),(54531/100000),cell1022⟩,
⟨(54531/100000),(54687/100000),cell1023⟩,
⟨(54687/100000),(54843/100000),cell1024⟩,
⟨(54843/100000),(11/20),cell1025⟩,
⟨(11/20),(13789/25000),cell1026⟩,
⟨(13789/25000),(3457/6250),cell1027⟩,
⟨(3457/6250),(89/160),cell1028⟩,
⟨(89/160),(55937/100000),cell1029⟩,
⟨(55937/100000),(9/16),cell1030⟩,
⟨(9/16),(28281/50000),cell1031⟩,
⟨(28281/50000),(91/160),cell1032⟩,
⟨(91/160),(57187/100000),cell1033⟩,
⟨(57187/100000),(23/40),cell1034⟩,
⟨(23/40),(93/160),cell1035⟩,
⟨(93/160),(47/80),cell1036⟩,
⟨(47/80),(19/32),cell1037⟩,
⟨(19/32),(3/5),cell1038⟩,
⟨(3/5),(61/100),cell1039⟩,
⟨(61/100),(31/50),cell1040⟩,
⟨(31/50),(16/25),cell1041⟩,
⟨(16/25),(33/50),cell1042⟩,
⟨(33/50),(17/25),cell1043⟩,
⟨(17/25),(37/50),cell1044⟩,
⟨(37/50),(4/5),cell1045⟩,
⟨(4/5),(1/1),cell1046⟩]⟩
theorem band047_valid : ∀c∈band047.value,c.value.Valid := by
  simp only [band047, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0992_valid,cell0993_valid,cell0994_valid,cell0995_valid,cell0996_valid,cell0997_valid,cell0998_valid,cell0999_valid,cell1000_valid,cell1001_valid,cell1002_valid,cell1003_valid,cell1004_valid,cell1005_valid,cell1006_valid,cell1007_valid,cell1008_valid,cell1009_valid,cell1010_valid,cell1011_valid,cell1012_valid,cell1013_valid,cell1014_valid,cell1015_valid,cell1016_valid,cell1017_valid,cell1018_valid,cell1019_valid,cell1020_valid,cell1021_valid,cell1022_valid,cell1023_valid,cell1024_valid,cell1025_valid,cell1026_valid,cell1027_valid,cell1028_valid,cell1029_valid,cell1030_valid,cell1031_valid,cell1032_valid,cell1033_valid,cell1034_valid,cell1035_valid,cell1036_valid,cell1037_valid,cell1038_valid,cell1039_valid,cell1040_valid,cell1041_valid,cell1042_valid,cell1043_valid,cell1044_valid,cell1045_valid,cell1046_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

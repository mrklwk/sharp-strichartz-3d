module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch093
import all Strichartz.RadialCell30Batch093
public import Strichartz.RadialCell30Batch094
import all Strichartz.RadialCell30Batch094
public import Strichartz.RadialCell30Batch095
import all Strichartz.RadialCell30Batch095
public import Strichartz.RadialCell30Batch096
import all Strichartz.RadialCell30Batch096
public import Strichartz.RadialCell30Batch097
import all Strichartz.RadialCell30Batch097
public import Strichartz.RadialCell30Batch098
import all Strichartz.RadialCell30Batch098
public import Strichartz.RadialCell30Batch099
import all Strichartz.RadialCell30Batch099

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band046 : CellBand := ⟨(2/5),(101/250),[
⟨(0/1),(41/200),cell0937⟩,
⟨(41/200),(41/100),cell0938⟩,
⟨(41/100),(87/200),cell0939⟩,
⟨(87/200),(179/400),cell0940⟩,
⟨(179/400),(23/50),cell0941⟩,
⟨(23/50),(47/100),cell0942⟩,
⟨(47/100),(19/40),cell0943⟩,
⟨(19/40),(12/25),cell0944⟩,
⟨(12/25),(97/200),cell0945⟩,
⟨(97/200),(49/100),cell0946⟩,
⟨(49/100),(99/200),cell0947⟩,
⟨(99/200),(199/400),cell0948⟩,
⟨(199/400),(1/2),cell0949⟩,
⟨(1/2),(12539/25000),cell0950⟩,
⟨(12539/25000),(6289/12500),cell0951⟩,
⟨(6289/12500),(81/160),cell0952⟩,
⟨(81/160),(50937/100000),cell0953⟩,
⟨(50937/100000),(41/80),cell0954⟩,
⟨(41/80),(25781/50000),cell0955⟩,
⟨(25781/50000),(83/160),cell0956⟩,
⟨(83/160),(52187/100000),cell0957⟩,
⟨(52187/100000),(21/40),cell0958⟩,
⟨(21/40),(13203/25000),cell0959⟩,
⟨(13203/25000),(17/32),cell0960⟩,
⟨(17/32),(53437/100000),cell0961⟩,
⟨(53437/100000),(43/80),cell0962⟩,
⟨(43/80),(26953/50000),cell0963⟩,
⟨(26953/50000),(27031/50000),cell0964⟩,
⟨(27031/50000),(27109/50000),cell0965⟩,
⟨(27109/50000),(87/160),cell0966⟩,
⟨(87/160),(54531/100000),cell0967⟩,
⟨(54531/100000),(54687/100000),cell0968⟩,
⟨(54687/100000),(54843/100000),cell0969⟩,
⟨(54843/100000),(11/20),cell0970⟩,
⟨(11/20),(13789/25000),cell0971⟩,
⟨(13789/25000),(3457/6250),cell0972⟩,
⟨(3457/6250),(89/160),cell0973⟩,
⟨(89/160),(55937/100000),cell0974⟩,
⟨(55937/100000),(9/16),cell0975⟩,
⟨(9/16),(28281/50000),cell0976⟩,
⟨(28281/50000),(91/160),cell0977⟩,
⟨(91/160),(57187/100000),cell0978⟩,
⟨(57187/100000),(23/40),cell0979⟩,
⟨(23/40),(93/160),cell0980⟩,
⟨(93/160),(47/80),cell0981⟩,
⟨(47/80),(19/32),cell0982⟩,
⟨(19/32),(3/5),cell0983⟩,
⟨(3/5),(61/100),cell0984⟩,
⟨(61/100),(31/50),cell0985⟩,
⟨(31/50),(16/25),cell0986⟩,
⟨(16/25),(33/50),cell0987⟩,
⟨(33/50),(17/25),cell0988⟩,
⟨(17/25),(37/50),cell0989⟩,
⟨(37/50),(4/5),cell0990⟩,
⟨(4/5),(1/1),cell0991⟩]⟩
theorem band046_valid : ∀c∈band046.value,c.value.Valid := by
  simp only [band046, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0937_valid,cell0938_valid,cell0939_valid,cell0940_valid,cell0941_valid,cell0942_valid,cell0943_valid,cell0944_valid,cell0945_valid,cell0946_valid,cell0947_valid,cell0948_valid,cell0949_valid,cell0950_valid,cell0951_valid,cell0952_valid,cell0953_valid,cell0954_valid,cell0955_valid,cell0956_valid,cell0957_valid,cell0958_valid,cell0959_valid,cell0960_valid,cell0961_valid,cell0962_valid,cell0963_valid,cell0964_valid,cell0965_valid,cell0966_valid,cell0967_valid,cell0968_valid,cell0969_valid,cell0970_valid,cell0971_valid,cell0972_valid,cell0973_valid,cell0974_valid,cell0975_valid,cell0976_valid,cell0977_valid,cell0978_valid,cell0979_valid,cell0980_valid,cell0981_valid,cell0982_valid,cell0983_valid,cell0984_valid,cell0985_valid,cell0986_valid,cell0987_valid,cell0988_valid,cell0989_valid,cell0990_valid,cell0991_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

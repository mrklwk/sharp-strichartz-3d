module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch061
import all Strichartz.RadialCell30Batch061
public import Strichartz.RadialCell30Batch062
import all Strichartz.RadialCell30Batch062
public import Strichartz.RadialCell30Batch063
import all Strichartz.RadialCell30Batch063
public import Strichartz.RadialCell30Batch064
import all Strichartz.RadialCell30Batch064
public import Strichartz.RadialCell30Batch065
import all Strichartz.RadialCell30Batch065
public import Strichartz.RadialCell30Batch066
import all Strichartz.RadialCell30Batch066
public import Strichartz.RadialCell30Batch067
import all Strichartz.RadialCell30Batch067

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band040 : CellBand := ⟨(47/125),(19/50),[
⟨(0/1),(41/100),cell0616⟩,
⟨(41/100),(87/200),cell0617⟩,
⟨(87/200),(179/400),cell0618⟩,
⟨(179/400),(23/50),cell0619⟩,
⟨(23/50),(47/100),cell0620⟩,
⟨(47/100),(12/25),cell0621⟩,
⟨(12/25),(97/200),cell0622⟩,
⟨(97/200),(49/100),cell0623⟩,
⟨(49/100),(99/200),cell0624⟩,
⟨(99/200),(199/400),cell0625⟩,
⟨(199/400),(1/2),cell0626⟩,
⟨(1/2),(6289/12500),cell0627⟩,
⟨(6289/12500),(81/160),cell0628⟩,
⟨(81/160),(50937/100000),cell0629⟩,
⟨(50937/100000),(41/80),cell0630⟩,
⟨(41/80),(25781/50000),cell0631⟩,
⟨(25781/50000),(83/160),cell0632⟩,
⟨(83/160),(52187/100000),cell0633⟩,
⟨(52187/100000),(21/40),cell0634⟩,
⟨(21/40),(13203/25000),cell0635⟩,
⟨(13203/25000),(17/32),cell0636⟩,
⟨(17/32),(53437/100000),cell0637⟩,
⟨(53437/100000),(43/80),cell0638⟩,
⟨(43/80),(26953/50000),cell0639⟩,
⟨(26953/50000),(27031/50000),cell0640⟩,
⟨(27031/50000),(27109/50000),cell0641⟩,
⟨(27109/50000),(87/160),cell0642⟩,
⟨(87/160),(54531/100000),cell0643⟩,
⟨(54531/100000),(54687/100000),cell0644⟩,
⟨(54687/100000),(54843/100000),cell0645⟩,
⟨(54843/100000),(11/20),cell0646⟩,
⟨(11/20),(13789/25000),cell0647⟩,
⟨(13789/25000),(3457/6250),cell0648⟩,
⟨(3457/6250),(89/160),cell0649⟩,
⟨(89/160),(55937/100000),cell0650⟩,
⟨(55937/100000),(9/16),cell0651⟩,
⟨(9/16),(28281/50000),cell0652⟩,
⟨(28281/50000),(91/160),cell0653⟩,
⟨(91/160),(57187/100000),cell0654⟩,
⟨(57187/100000),(23/40),cell0655⟩,
⟨(23/40),(14453/25000),cell0656⟩,
⟨(14453/25000),(93/160),cell0657⟩,
⟨(93/160),(58437/100000),cell0658⟩,
⟨(58437/100000),(47/80),cell0659⟩,
⟨(47/80),(29531/50000),cell0660⟩,
⟨(29531/50000),(19/32),cell0661⟩,
⟨(19/32),(59687/100000),cell0662⟩,
⟨(59687/100000),(3/5),cell0663⟩,
⟨(3/5),(121/200),cell0664⟩,
⟨(121/200),(61/100),cell0665⟩,
⟨(61/100),(31/50),cell0666⟩,
⟨(31/50),(63/100),cell0667⟩,
⟨(63/100),(16/25),cell0668⟩,
⟨(16/25),(33/50),cell0669⟩,
⟨(33/50),(17/25),cell0670⟩,
⟨(17/25),(37/50),cell0671⟩,
⟨(37/50),(4/5),cell0672⟩,
⟨(4/5),(1/1),cell0673⟩]⟩
theorem band040_valid : ∀c∈band040.value,c.value.Valid := by
  simp only [band040, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0616_valid,cell0617_valid,cell0618_valid,cell0619_valid,cell0620_valid,cell0621_valid,cell0622_valid,cell0623_valid,cell0624_valid,cell0625_valid,cell0626_valid,cell0627_valid,cell0628_valid,cell0629_valid,cell0630_valid,cell0631_valid,cell0632_valid,cell0633_valid,cell0634_valid,cell0635_valid,cell0636_valid,cell0637_valid,cell0638_valid,cell0639_valid,cell0640_valid,cell0641_valid,cell0642_valid,cell0643_valid,cell0644_valid,cell0645_valid,cell0646_valid,cell0647_valid,cell0648_valid,cell0649_valid,cell0650_valid,cell0651_valid,cell0652_valid,cell0653_valid,cell0654_valid,cell0655_valid,cell0656_valid,cell0657_valid,cell0658_valid,cell0659_valid,cell0660_valid,cell0661_valid,cell0662_valid,cell0663_valid,cell0664_valid,cell0665_valid,cell0666_valid,cell0667_valid,cell0668_valid,cell0669_valid,cell0670_valid,cell0671_valid,cell0672_valid,cell0673_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

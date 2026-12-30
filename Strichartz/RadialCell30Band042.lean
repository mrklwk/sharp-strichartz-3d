module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch072
import all Strichartz.RadialCell30Batch072
public import Strichartz.RadialCell30Batch073
import all Strichartz.RadialCell30Batch073
public import Strichartz.RadialCell30Batch074
import all Strichartz.RadialCell30Batch074
public import Strichartz.RadialCell30Batch075
import all Strichartz.RadialCell30Batch075
public import Strichartz.RadialCell30Batch076
import all Strichartz.RadialCell30Batch076
public import Strichartz.RadialCell30Batch077
import all Strichartz.RadialCell30Batch077
public import Strichartz.RadialCell30Batch078
import all Strichartz.RadialCell30Batch078

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band042 : CellBand := ⟨(48/125),(97/250),[
⟨(0/1),(41/100),cell0729⟩,
⟨(41/100),(87/200),cell0730⟩,
⟨(87/200),(179/400),cell0731⟩,
⟨(179/400),(23/50),cell0732⟩,
⟨(23/50),(47/100),cell0733⟩,
⟨(47/100),(12/25),cell0734⟩,
⟨(12/25),(97/200),cell0735⟩,
⟨(97/200),(49/100),cell0736⟩,
⟨(49/100),(99/200),cell0737⟩,
⟨(99/200),(199/400),cell0738⟩,
⟨(199/400),(1/2),cell0739⟩,
⟨(1/2),(6289/12500),cell0740⟩,
⟨(6289/12500),(81/160),cell0741⟩,
⟨(81/160),(50937/100000),cell0742⟩,
⟨(50937/100000),(41/80),cell0743⟩,
⟨(41/80),(25781/50000),cell0744⟩,
⟨(25781/50000),(83/160),cell0745⟩,
⟨(83/160),(52187/100000),cell0746⟩,
⟨(52187/100000),(21/40),cell0747⟩,
⟨(21/40),(13203/25000),cell0748⟩,
⟨(13203/25000),(17/32),cell0749⟩,
⟨(17/32),(53437/100000),cell0750⟩,
⟨(53437/100000),(43/80),cell0751⟩,
⟨(43/80),(27031/50000),cell0752⟩,
⟨(27031/50000),(27109/50000),cell0753⟩,
⟨(27109/50000),(87/160),cell0754⟩,
⟨(87/160),(54531/100000),cell0755⟩,
⟨(54531/100000),(54687/100000),cell0756⟩,
⟨(54687/100000),(54843/100000),cell0757⟩,
⟨(54843/100000),(11/20),cell0758⟩,
⟨(11/20),(13789/25000),cell0759⟩,
⟨(13789/25000),(3457/6250),cell0760⟩,
⟨(3457/6250),(89/160),cell0761⟩,
⟨(89/160),(55937/100000),cell0762⟩,
⟨(55937/100000),(9/16),cell0763⟩,
⟨(9/16),(28281/50000),cell0764⟩,
⟨(28281/50000),(91/160),cell0765⟩,
⟨(91/160),(57187/100000),cell0766⟩,
⟨(57187/100000),(23/40),cell0767⟩,
⟨(23/40),(93/160),cell0768⟩,
⟨(93/160),(47/80),cell0769⟩,
⟨(47/80),(19/32),cell0770⟩,
⟨(19/32),(3/5),cell0771⟩,
⟨(3/5),(121/200),cell0772⟩,
⟨(121/200),(61/100),cell0773⟩,
⟨(61/100),(31/50),cell0774⟩,
⟨(31/50),(63/100),cell0775⟩,
⟨(63/100),(16/25),cell0776⟩,
⟨(16/25),(33/50),cell0777⟩,
⟨(33/50),(17/25),cell0778⟩,
⟨(17/25),(37/50),cell0779⟩,
⟨(37/50),(4/5),cell0780⟩,
⟨(4/5),(1/1),cell0781⟩]⟩
theorem band042_valid : ∀c∈band042.value,c.value.Valid := by
  simp only [band042, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0729_valid,cell0730_valid,cell0731_valid,cell0732_valid,cell0733_valid,cell0734_valid,cell0735_valid,cell0736_valid,cell0737_valid,cell0738_valid,cell0739_valid,cell0740_valid,cell0741_valid,cell0742_valid,cell0743_valid,cell0744_valid,cell0745_valid,cell0746_valid,cell0747_valid,cell0748_valid,cell0749_valid,cell0750_valid,cell0751_valid,cell0752_valid,cell0753_valid,cell0754_valid,cell0755_valid,cell0756_valid,cell0757_valid,cell0758_valid,cell0759_valid,cell0760_valid,cell0761_valid,cell0762_valid,cell0763_valid,cell0764_valid,cell0765_valid,cell0766_valid,cell0767_valid,cell0768_valid,cell0769_valid,cell0770_valid,cell0771_valid,cell0772_valid,cell0773_valid,cell0774_valid,cell0775_valid,cell0776_valid,cell0777_valid,cell0778_valid,cell0779_valid,cell0780_valid,cell0781_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

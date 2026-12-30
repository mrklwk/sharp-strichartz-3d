module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch055
import all Strichartz.RadialCell30Batch055
public import Strichartz.RadialCell30Batch056
import all Strichartz.RadialCell30Batch056
public import Strichartz.RadialCell30Batch057
import all Strichartz.RadialCell30Batch057
public import Strichartz.RadialCell30Batch058
import all Strichartz.RadialCell30Batch058
public import Strichartz.RadialCell30Batch059
import all Strichartz.RadialCell30Batch059
public import Strichartz.RadialCell30Batch060
import all Strichartz.RadialCell30Batch060
public import Strichartz.RadialCell30Batch061
import all Strichartz.RadialCell30Batch061

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band039 : CellBand := ⟨(93/250),(47/125),[
⟨(0/1),(41/100),cell0556⟩,
⟨(41/100),(87/200),cell0557⟩,
⟨(87/200),(179/400),cell0558⟩,
⟨(179/400),(23/50),cell0559⟩,
⟨(23/50),(47/100),cell0560⟩,
⟨(47/100),(12/25),cell0561⟩,
⟨(12/25),(97/200),cell0562⟩,
⟨(97/200),(49/100),cell0563⟩,
⟨(49/100),(99/200),cell0564⟩,
⟨(99/200),(199/400),cell0565⟩,
⟨(199/400),(1/2),cell0566⟩,
⟨(1/2),(6289/12500),cell0567⟩,
⟨(6289/12500),(81/160),cell0568⟩,
⟨(81/160),(50937/100000),cell0569⟩,
⟨(50937/100000),(41/80),cell0570⟩,
⟨(41/80),(25781/50000),cell0571⟩,
⟨(25781/50000),(83/160),cell0572⟩,
⟨(83/160),(52187/100000),cell0573⟩,
⟨(52187/100000),(21/40),cell0574⟩,
⟨(21/40),(13203/25000),cell0575⟩,
⟨(13203/25000),(17/32),cell0576⟩,
⟨(17/32),(53437/100000),cell0577⟩,
⟨(53437/100000),(43/80),cell0578⟩,
⟨(43/80),(26953/50000),cell0579⟩,
⟨(26953/50000),(27031/50000),cell0580⟩,
⟨(27031/50000),(27109/50000),cell0581⟩,
⟨(27109/50000),(87/160),cell0582⟩,
⟨(87/160),(54531/100000),cell0583⟩,
⟨(54531/100000),(54687/100000),cell0584⟩,
⟨(54687/100000),(54843/100000),cell0585⟩,
⟨(54843/100000),(54921/100000),cell0586⟩,
⟨(54921/100000),(11/20),cell0587⟩,
⟨(11/20),(13789/25000),cell0588⟩,
⟨(13789/25000),(3457/6250),cell0589⟩,
⟨(3457/6250),(13867/25000),cell0590⟩,
⟨(13867/25000),(89/160),cell0591⟩,
⟨(89/160),(55937/100000),cell0592⟩,
⟨(55937/100000),(9/16),cell0593⟩,
⟨(9/16),(28281/50000),cell0594⟩,
⟨(28281/50000),(91/160),cell0595⟩,
⟨(91/160),(57187/100000),cell0596⟩,
⟨(57187/100000),(23/40),cell0597⟩,
⟨(23/40),(14453/25000),cell0598⟩,
⟨(14453/25000),(93/160),cell0599⟩,
⟨(93/160),(58437/100000),cell0600⟩,
⟨(58437/100000),(47/80),cell0601⟩,
⟨(47/80),(29531/50000),cell0602⟩,
⟨(29531/50000),(19/32),cell0603⟩,
⟨(19/32),(59687/100000),cell0604⟩,
⟨(59687/100000),(3/5),cell0605⟩,
⟨(3/5),(121/200),cell0606⟩,
⟨(121/200),(61/100),cell0607⟩,
⟨(61/100),(31/50),cell0608⟩,
⟨(31/50),(63/100),cell0609⟩,
⟨(63/100),(16/25),cell0610⟩,
⟨(16/25),(33/50),cell0611⟩,
⟨(33/50),(17/25),cell0612⟩,
⟨(17/25),(37/50),cell0613⟩,
⟨(37/50),(4/5),cell0614⟩,
⟨(4/5),(1/1),cell0615⟩]⟩
theorem band039_valid : ∀c∈band039.value,c.value.Valid := by
  simp only [band039, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0556_valid,cell0557_valid,cell0558_valid,cell0559_valid,cell0560_valid,cell0561_valid,cell0562_valid,cell0563_valid,cell0564_valid,cell0565_valid,cell0566_valid,cell0567_valid,cell0568_valid,cell0569_valid,cell0570_valid,cell0571_valid,cell0572_valid,cell0573_valid,cell0574_valid,cell0575_valid,cell0576_valid,cell0577_valid,cell0578_valid,cell0579_valid,cell0580_valid,cell0581_valid,cell0582_valid,cell0583_valid,cell0584_valid,cell0585_valid,cell0586_valid,cell0587_valid,cell0588_valid,cell0589_valid,cell0590_valid,cell0591_valid,cell0592_valid,cell0593_valid,cell0594_valid,cell0595_valid,cell0596_valid,cell0597_valid,cell0598_valid,cell0599_valid,cell0600_valid,cell0601_valid,cell0602_valid,cell0603_valid,cell0604_valid,cell0605_valid,cell0606_valid,cell0607_valid,cell0608_valid,cell0609_valid,cell0610_valid,cell0611_valid,cell0612_valid,cell0613_valid,cell0614_valid,cell0615_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

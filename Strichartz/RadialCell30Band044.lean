module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch083
import all Strichartz.RadialCell30Batch083
public import Strichartz.RadialCell30Batch084
import all Strichartz.RadialCell30Batch084
public import Strichartz.RadialCell30Batch085
import all Strichartz.RadialCell30Batch085
public import Strichartz.RadialCell30Batch086
import all Strichartz.RadialCell30Batch086
public import Strichartz.RadialCell30Batch087
import all Strichartz.RadialCell30Batch087
public import Strichartz.RadialCell30Batch088
import all Strichartz.RadialCell30Batch088

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band044 : CellBand := ⟨(49/125),(99/250),[
⟨(0/1),(41/200),cell0834⟩,
⟨(41/200),(41/100),cell0835⟩,
⟨(41/100),(87/200),cell0836⟩,
⟨(87/200),(179/400),cell0837⟩,
⟨(179/400),(23/50),cell0838⟩,
⟨(23/50),(47/100),cell0839⟩,
⟨(47/100),(12/25),cell0840⟩,
⟨(12/25),(97/200),cell0841⟩,
⟨(97/200),(49/100),cell0842⟩,
⟨(49/100),(99/200),cell0843⟩,
⟨(99/200),(199/400),cell0844⟩,
⟨(199/400),(1/2),cell0845⟩,
⟨(1/2),(6289/12500),cell0846⟩,
⟨(6289/12500),(81/160),cell0847⟩,
⟨(81/160),(50937/100000),cell0848⟩,
⟨(50937/100000),(41/80),cell0849⟩,
⟨(41/80),(25781/50000),cell0850⟩,
⟨(25781/50000),(83/160),cell0851⟩,
⟨(83/160),(52187/100000),cell0852⟩,
⟨(52187/100000),(21/40),cell0853⟩,
⟨(21/40),(13203/25000),cell0854⟩,
⟨(13203/25000),(17/32),cell0855⟩,
⟨(17/32),(53437/100000),cell0856⟩,
⟨(53437/100000),(43/80),cell0857⟩,
⟨(43/80),(27031/50000),cell0858⟩,
⟨(27031/50000),(27109/50000),cell0859⟩,
⟨(27109/50000),(87/160),cell0860⟩,
⟨(87/160),(54531/100000),cell0861⟩,
⟨(54531/100000),(54687/100000),cell0862⟩,
⟨(54687/100000),(54843/100000),cell0863⟩,
⟨(54843/100000),(11/20),cell0864⟩,
⟨(11/20),(13789/25000),cell0865⟩,
⟨(13789/25000),(3457/6250),cell0866⟩,
⟨(3457/6250),(89/160),cell0867⟩,
⟨(89/160),(55937/100000),cell0868⟩,
⟨(55937/100000),(9/16),cell0869⟩,
⟨(9/16),(28281/50000),cell0870⟩,
⟨(28281/50000),(91/160),cell0871⟩,
⟨(91/160),(23/40),cell0872⟩,
⟨(23/40),(93/160),cell0873⟩,
⟨(93/160),(47/80),cell0874⟩,
⟨(47/80),(19/32),cell0875⟩,
⟨(19/32),(3/5),cell0876⟩,
⟨(3/5),(61/100),cell0877⟩,
⟨(61/100),(31/50),cell0878⟩,
⟨(31/50),(16/25),cell0879⟩,
⟨(16/25),(33/50),cell0880⟩,
⟨(33/50),(17/25),cell0881⟩,
⟨(17/25),(37/50),cell0882⟩,
⟨(37/50),(4/5),cell0883⟩,
⟨(4/5),(1/1),cell0884⟩]⟩
theorem band044_valid : ∀c∈band044.value,c.value.Valid := by
  simp only [band044, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0834_valid,cell0835_valid,cell0836_valid,cell0837_valid,cell0838_valid,cell0839_valid,cell0840_valid,cell0841_valid,cell0842_valid,cell0843_valid,cell0844_valid,cell0845_valid,cell0846_valid,cell0847_valid,cell0848_valid,cell0849_valid,cell0850_valid,cell0851_valid,cell0852_valid,cell0853_valid,cell0854_valid,cell0855_valid,cell0856_valid,cell0857_valid,cell0858_valid,cell0859_valid,cell0860_valid,cell0861_valid,cell0862_valid,cell0863_valid,cell0864_valid,cell0865_valid,cell0866_valid,cell0867_valid,cell0868_valid,cell0869_valid,cell0870_valid,cell0871_valid,cell0872_valid,cell0873_valid,cell0874_valid,cell0875_valid,cell0876_valid,cell0877_valid,cell0878_valid,cell0879_valid,cell0880_valid,cell0881_valid,cell0882_valid,cell0883_valid,cell0884_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

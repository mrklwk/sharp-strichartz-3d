module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch042
import all Strichartz.RadialCell30Batch042
public import Strichartz.RadialCell30Batch043
import all Strichartz.RadialCell30Batch043
public import Strichartz.RadialCell30Batch044
import all Strichartz.RadialCell30Batch044
public import Strichartz.RadialCell30Batch045
import all Strichartz.RadialCell30Batch045
public import Strichartz.RadialCell30Batch046
import all Strichartz.RadialCell30Batch046
public import Strichartz.RadialCell30Batch047
import all Strichartz.RadialCell30Batch047
public import Strichartz.RadialCell30Batch048
import all Strichartz.RadialCell30Batch048
public import Strichartz.RadialCell30Batch049
import all Strichartz.RadialCell30Batch049

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band037 : CellBand := ⟨(91/250),(46/125),[
⟨(0/1),(41/100),cell0422⟩,
⟨(41/100),(87/200),cell0423⟩,
⟨(87/200),(179/400),cell0424⟩,
⟨(179/400),(23/50),cell0425⟩,
⟨(23/50),(47/100),cell0426⟩,
⟨(47/100),(12/25),cell0427⟩,
⟨(12/25),(97/200),cell0428⟩,
⟨(97/200),(49/100),cell0429⟩,
⟨(49/100),(99/200),cell0430⟩,
⟨(99/200),(199/400),cell0431⟩,
⟨(199/400),(1/2),cell0432⟩,
⟨(1/2),(12539/25000),cell0433⟩,
⟨(12539/25000),(6289/12500),cell0434⟩,
⟨(6289/12500),(12617/25000),cell0435⟩,
⟨(12617/25000),(81/160),cell0436⟩,
⟨(81/160),(50937/100000),cell0437⟩,
⟨(50937/100000),(41/80),cell0438⟩,
⟨(41/80),(25781/50000),cell0439⟩,
⟨(25781/50000),(83/160),cell0440⟩,
⟨(83/160),(52187/100000),cell0441⟩,
⟨(52187/100000),(21/40),cell0442⟩,
⟨(21/40),(13203/25000),cell0443⟩,
⟨(13203/25000),(17/32),cell0444⟩,
⟨(17/32),(53281/100000),cell0445⟩,
⟨(53281/100000),(53437/100000),cell0446⟩,
⟨(53437/100000),(53593/100000),cell0447⟩,
⟨(53593/100000),(43/80),cell0448⟩,
⟨(43/80),(26953/50000),cell0449⟩,
⟨(26953/50000),(27031/50000),cell0450⟩,
⟨(27031/50000),(27109/50000),cell0451⟩,
⟨(27109/50000),(87/160),cell0452⟩,
⟨(87/160),(54453/100000),cell0453⟩,
⟨(54453/100000),(54531/100000),cell0454⟩,
⟨(54531/100000),(54609/100000),cell0455⟩,
⟨(54609/100000),(54687/100000),cell0456⟩,
⟨(54687/100000),(10953/20000),cell0457⟩,
⟨(10953/20000),(54843/100000),cell0458⟩,
⟨(54843/100000),(54921/100000),cell0459⟩,
⟨(54921/100000),(11/20),cell0460⟩,
⟨(11/20),(27539/50000),cell0461⟩,
⟨(27539/50000),(13789/25000),cell0462⟩,
⟨(13789/25000),(27617/50000),cell0463⟩,
⟨(27617/50000),(3457/6250),cell0464⟩,
⟨(3457/6250),(13867/25000),cell0465⟩,
⟨(13867/25000),(89/160),cell0466⟩,
⟨(89/160),(55781/100000),cell0467⟩,
⟨(55781/100000),(55937/100000),cell0468⟩,
⟨(55937/100000),(9/16),cell0469⟩,
⟨(9/16),(28281/50000),cell0470⟩,
⟨(28281/50000),(91/160),cell0471⟩,
⟨(91/160),(57187/100000),cell0472⟩,
⟨(57187/100000),(23/40),cell0473⟩,
⟨(23/40),(14453/25000),cell0474⟩,
⟨(14453/25000),(93/160),cell0475⟩,
⟨(93/160),(58437/100000),cell0476⟩,
⟨(58437/100000),(47/80),cell0477⟩,
⟨(47/80),(29531/50000),cell0478⟩,
⟨(29531/50000),(19/32),cell0479⟩,
⟨(19/32),(59687/100000),cell0480⟩,
⟨(59687/100000),(3/5),cell0481⟩,
⟨(3/5),(121/200),cell0482⟩,
⟨(121/200),(61/100),cell0483⟩,
⟨(61/100),(31/50),cell0484⟩,
⟨(31/50),(63/100),cell0485⟩,
⟨(63/100),(16/25),cell0486⟩,
⟨(16/25),(33/50),cell0487⟩,
⟨(33/50),(17/25),cell0488⟩,
⟨(17/25),(37/50),cell0489⟩,
⟨(37/50),(4/5),cell0490⟩,
⟨(4/5),(1/1),cell0491⟩]⟩
theorem band037_valid : ∀c∈band037.value,c.value.Valid := by
  simp only [band037, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0422_valid,cell0423_valid,cell0424_valid,cell0425_valid,cell0426_valid,cell0427_valid,cell0428_valid,cell0429_valid,cell0430_valid,cell0431_valid,cell0432_valid,cell0433_valid,cell0434_valid,cell0435_valid,cell0436_valid,cell0437_valid,cell0438_valid,cell0439_valid,cell0440_valid,cell0441_valid,cell0442_valid,cell0443_valid,cell0444_valid,cell0445_valid,cell0446_valid,cell0447_valid,cell0448_valid,cell0449_valid,cell0450_valid,cell0451_valid,cell0452_valid,cell0453_valid,cell0454_valid,cell0455_valid,cell0456_valid,cell0457_valid,cell0458_valid,cell0459_valid,cell0460_valid,cell0461_valid,cell0462_valid,cell0463_valid,cell0464_valid,cell0465_valid,cell0466_valid,cell0467_valid,cell0468_valid,cell0469_valid,cell0470_valid,cell0471_valid,cell0472_valid,cell0473_valid,cell0474_valid,cell0475_valid,cell0476_valid,cell0477_valid,cell0478_valid,cell0479_valid,cell0480_valid,cell0481_valid,cell0482_valid,cell0483_valid,cell0484_valid,cell0485_valid,cell0486_valid,cell0487_valid,cell0488_valid,cell0489_valid,cell0490_valid,cell0491_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

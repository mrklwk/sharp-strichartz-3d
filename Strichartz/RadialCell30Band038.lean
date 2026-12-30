module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch049
import all Strichartz.RadialCell30Batch049
public import Strichartz.RadialCell30Batch050
import all Strichartz.RadialCell30Batch050
public import Strichartz.RadialCell30Batch051
import all Strichartz.RadialCell30Batch051
public import Strichartz.RadialCell30Batch052
import all Strichartz.RadialCell30Batch052
public import Strichartz.RadialCell30Batch053
import all Strichartz.RadialCell30Batch053
public import Strichartz.RadialCell30Batch054
import all Strichartz.RadialCell30Batch054
public import Strichartz.RadialCell30Batch055
import all Strichartz.RadialCell30Batch055

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band038 : CellBand := ⟨(46/125),(93/250),[
⟨(0/1),(41/100),cell0492⟩,
⟨(41/100),(87/200),cell0493⟩,
⟨(87/200),(179/400),cell0494⟩,
⟨(179/400),(23/50),cell0495⟩,
⟨(23/50),(47/100),cell0496⟩,
⟨(47/100),(12/25),cell0497⟩,
⟨(12/25),(97/200),cell0498⟩,
⟨(97/200),(49/100),cell0499⟩,
⟨(49/100),(99/200),cell0500⟩,
⟨(99/200),(199/400),cell0501⟩,
⟨(199/400),(1/2),cell0502⟩,
⟨(1/2),(12539/25000),cell0503⟩,
⟨(12539/25000),(6289/12500),cell0504⟩,
⟨(6289/12500),(81/160),cell0505⟩,
⟨(81/160),(50937/100000),cell0506⟩,
⟨(50937/100000),(41/80),cell0507⟩,
⟨(41/80),(25781/50000),cell0508⟩,
⟨(25781/50000),(83/160),cell0509⟩,
⟨(83/160),(52187/100000),cell0510⟩,
⟨(52187/100000),(21/40),cell0511⟩,
⟨(21/40),(13203/25000),cell0512⟩,
⟨(13203/25000),(17/32),cell0513⟩,
⟨(17/32),(53437/100000),cell0514⟩,
⟨(53437/100000),(53593/100000),cell0515⟩,
⟨(53593/100000),(43/80),cell0516⟩,
⟨(43/80),(26953/50000),cell0517⟩,
⟨(26953/50000),(27031/50000),cell0518⟩,
⟨(27031/50000),(27109/50000),cell0519⟩,
⟨(27109/50000),(87/160),cell0520⟩,
⟨(87/160),(54531/100000),cell0521⟩,
⟨(54531/100000),(54609/100000),cell0522⟩,
⟨(54609/100000),(54687/100000),cell0523⟩,
⟨(54687/100000),(10953/20000),cell0524⟩,
⟨(10953/20000),(54843/100000),cell0525⟩,
⟨(54843/100000),(54921/100000),cell0526⟩,
⟨(54921/100000),(11/20),cell0527⟩,
⟨(11/20),(13789/25000),cell0528⟩,
⟨(13789/25000),(3457/6250),cell0529⟩,
⟨(3457/6250),(13867/25000),cell0530⟩,
⟨(13867/25000),(89/160),cell0531⟩,
⟨(89/160),(55937/100000),cell0532⟩,
⟨(55937/100000),(9/16),cell0533⟩,
⟨(9/16),(28281/50000),cell0534⟩,
⟨(28281/50000),(91/160),cell0535⟩,
⟨(91/160),(57187/100000),cell0536⟩,
⟨(57187/100000),(23/40),cell0537⟩,
⟨(23/40),(14453/25000),cell0538⟩,
⟨(14453/25000),(93/160),cell0539⟩,
⟨(93/160),(58437/100000),cell0540⟩,
⟨(58437/100000),(47/80),cell0541⟩,
⟨(47/80),(29531/50000),cell0542⟩,
⟨(29531/50000),(19/32),cell0543⟩,
⟨(19/32),(59687/100000),cell0544⟩,
⟨(59687/100000),(3/5),cell0545⟩,
⟨(3/5),(121/200),cell0546⟩,
⟨(121/200),(61/100),cell0547⟩,
⟨(61/100),(31/50),cell0548⟩,
⟨(31/50),(63/100),cell0549⟩,
⟨(63/100),(16/25),cell0550⟩,
⟨(16/25),(33/50),cell0551⟩,
⟨(33/50),(17/25),cell0552⟩,
⟨(17/25),(37/50),cell0553⟩,
⟨(37/50),(4/5),cell0554⟩,
⟨(4/5),(1/1),cell0555⟩]⟩
theorem band038_valid : ∀c∈band038.value,c.value.Valid := by
  simp only [band038, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0492_valid,cell0493_valid,cell0494_valid,cell0495_valid,cell0496_valid,cell0497_valid,cell0498_valid,cell0499_valid,cell0500_valid,cell0501_valid,cell0502_valid,cell0503_valid,cell0504_valid,cell0505_valid,cell0506_valid,cell0507_valid,cell0508_valid,cell0509_valid,cell0510_valid,cell0511_valid,cell0512_valid,cell0513_valid,cell0514_valid,cell0515_valid,cell0516_valid,cell0517_valid,cell0518_valid,cell0519_valid,cell0520_valid,cell0521_valid,cell0522_valid,cell0523_valid,cell0524_valid,cell0525_valid,cell0526_valid,cell0527_valid,cell0528_valid,cell0529_valid,cell0530_valid,cell0531_valid,cell0532_valid,cell0533_valid,cell0534_valid,cell0535_valid,cell0536_valid,cell0537_valid,cell0538_valid,cell0539_valid,cell0540_valid,cell0541_valid,cell0542_valid,cell0543_valid,cell0544_valid,cell0545_valid,cell0546_valid,cell0547_valid,cell0548_valid,cell0549_valid,cell0550_valid,cell0551_valid,cell0552_valid,cell0553_valid,cell0554_valid,cell0555_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

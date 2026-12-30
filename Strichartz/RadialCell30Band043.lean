module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch078
import all Strichartz.RadialCell30Batch078
public import Strichartz.RadialCell30Batch079
import all Strichartz.RadialCell30Batch079
public import Strichartz.RadialCell30Batch080
import all Strichartz.RadialCell30Batch080
public import Strichartz.RadialCell30Batch081
import all Strichartz.RadialCell30Batch081
public import Strichartz.RadialCell30Batch082
import all Strichartz.RadialCell30Batch082
public import Strichartz.RadialCell30Batch083
import all Strichartz.RadialCell30Batch083

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band043 : CellBand := ⟨(97/250),(49/125),[
⟨(0/1),(41/100),cell0782⟩,
⟨(41/100),(87/200),cell0783⟩,
⟨(87/200),(179/400),cell0784⟩,
⟨(179/400),(23/50),cell0785⟩,
⟨(23/50),(47/100),cell0786⟩,
⟨(47/100),(12/25),cell0787⟩,
⟨(12/25),(97/200),cell0788⟩,
⟨(97/200),(49/100),cell0789⟩,
⟨(49/100),(99/200),cell0790⟩,
⟨(99/200),(199/400),cell0791⟩,
⟨(199/400),(1/2),cell0792⟩,
⟨(1/2),(6289/12500),cell0793⟩,
⟨(6289/12500),(81/160),cell0794⟩,
⟨(81/160),(50937/100000),cell0795⟩,
⟨(50937/100000),(41/80),cell0796⟩,
⟨(41/80),(25781/50000),cell0797⟩,
⟨(25781/50000),(83/160),cell0798⟩,
⟨(83/160),(52187/100000),cell0799⟩,
⟨(52187/100000),(21/40),cell0800⟩,
⟨(21/40),(13203/25000),cell0801⟩,
⟨(13203/25000),(17/32),cell0802⟩,
⟨(17/32),(53437/100000),cell0803⟩,
⟨(53437/100000),(43/80),cell0804⟩,
⟨(43/80),(27031/50000),cell0805⟩,
⟨(27031/50000),(27109/50000),cell0806⟩,
⟨(27109/50000),(87/160),cell0807⟩,
⟨(87/160),(54531/100000),cell0808⟩,
⟨(54531/100000),(54687/100000),cell0809⟩,
⟨(54687/100000),(54843/100000),cell0810⟩,
⟨(54843/100000),(11/20),cell0811⟩,
⟨(11/20),(13789/25000),cell0812⟩,
⟨(13789/25000),(3457/6250),cell0813⟩,
⟨(3457/6250),(89/160),cell0814⟩,
⟨(89/160),(55937/100000),cell0815⟩,
⟨(55937/100000),(9/16),cell0816⟩,
⟨(9/16),(28281/50000),cell0817⟩,
⟨(28281/50000),(91/160),cell0818⟩,
⟨(91/160),(23/40),cell0819⟩,
⟨(23/40),(93/160),cell0820⟩,
⟨(93/160),(47/80),cell0821⟩,
⟨(47/80),(19/32),cell0822⟩,
⟨(19/32),(3/5),cell0823⟩,
⟨(3/5),(121/200),cell0824⟩,
⟨(121/200),(61/100),cell0825⟩,
⟨(61/100),(31/50),cell0826⟩,
⟨(31/50),(63/100),cell0827⟩,
⟨(63/100),(16/25),cell0828⟩,
⟨(16/25),(33/50),cell0829⟩,
⟨(33/50),(17/25),cell0830⟩,
⟨(17/25),(37/50),cell0831⟩,
⟨(37/50),(4/5),cell0832⟩,
⟨(4/5),(1/1),cell0833⟩]⟩
theorem band043_valid : ∀c∈band043.value,c.value.Valid := by
  simp only [band043, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0782_valid,cell0783_valid,cell0784_valid,cell0785_valid,cell0786_valid,cell0787_valid,cell0788_valid,cell0789_valid,cell0790_valid,cell0791_valid,cell0792_valid,cell0793_valid,cell0794_valid,cell0795_valid,cell0796_valid,cell0797_valid,cell0798_valid,cell0799_valid,cell0800_valid,cell0801_valid,cell0802_valid,cell0803_valid,cell0804_valid,cell0805_valid,cell0806_valid,cell0807_valid,cell0808_valid,cell0809_valid,cell0810_valid,cell0811_valid,cell0812_valid,cell0813_valid,cell0814_valid,cell0815_valid,cell0816_valid,cell0817_valid,cell0818_valid,cell0819_valid,cell0820_valid,cell0821_valid,cell0822_valid,cell0823_valid,cell0824_valid,cell0825_valid,cell0826_valid,cell0827_valid,cell0828_valid,cell0829_valid,cell0830_valid,cell0831_valid,cell0832_valid,cell0833_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

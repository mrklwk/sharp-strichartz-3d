module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch067
import all Strichartz.RadialCell30Batch067
public import Strichartz.RadialCell30Batch068
import all Strichartz.RadialCell30Batch068
public import Strichartz.RadialCell30Batch069
import all Strichartz.RadialCell30Batch069
public import Strichartz.RadialCell30Batch070
import all Strichartz.RadialCell30Batch070
public import Strichartz.RadialCell30Batch071
import all Strichartz.RadialCell30Batch071
public import Strichartz.RadialCell30Batch072
import all Strichartz.RadialCell30Batch072

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band041 : CellBand := ⟨(19/50),(48/125),[
⟨(0/1),(41/100),cell0674⟩,
⟨(41/100),(87/200),cell0675⟩,
⟨(87/200),(179/400),cell0676⟩,
⟨(179/400),(23/50),cell0677⟩,
⟨(23/50),(47/100),cell0678⟩,
⟨(47/100),(12/25),cell0679⟩,
⟨(12/25),(97/200),cell0680⟩,
⟨(97/200),(49/100),cell0681⟩,
⟨(49/100),(99/200),cell0682⟩,
⟨(99/200),(199/400),cell0683⟩,
⟨(199/400),(1/2),cell0684⟩,
⟨(1/2),(6289/12500),cell0685⟩,
⟨(6289/12500),(81/160),cell0686⟩,
⟨(81/160),(50937/100000),cell0687⟩,
⟨(50937/100000),(41/80),cell0688⟩,
⟨(41/80),(25781/50000),cell0689⟩,
⟨(25781/50000),(83/160),cell0690⟩,
⟨(83/160),(52187/100000),cell0691⟩,
⟨(52187/100000),(21/40),cell0692⟩,
⟨(21/40),(13203/25000),cell0693⟩,
⟨(13203/25000),(17/32),cell0694⟩,
⟨(17/32),(53437/100000),cell0695⟩,
⟨(53437/100000),(43/80),cell0696⟩,
⟨(43/80),(27031/50000),cell0697⟩,
⟨(27031/50000),(27109/50000),cell0698⟩,
⟨(27109/50000),(87/160),cell0699⟩,
⟨(87/160),(54531/100000),cell0700⟩,
⟨(54531/100000),(54687/100000),cell0701⟩,
⟨(54687/100000),(54843/100000),cell0702⟩,
⟨(54843/100000),(11/20),cell0703⟩,
⟨(11/20),(13789/25000),cell0704⟩,
⟨(13789/25000),(3457/6250),cell0705⟩,
⟨(3457/6250),(89/160),cell0706⟩,
⟨(89/160),(55937/100000),cell0707⟩,
⟨(55937/100000),(9/16),cell0708⟩,
⟨(9/16),(28281/50000),cell0709⟩,
⟨(28281/50000),(91/160),cell0710⟩,
⟨(91/160),(57187/100000),cell0711⟩,
⟨(57187/100000),(23/40),cell0712⟩,
⟨(23/40),(93/160),cell0713⟩,
⟨(93/160),(47/80),cell0714⟩,
⟨(47/80),(29531/50000),cell0715⟩,
⟨(29531/50000),(19/32),cell0716⟩,
⟨(19/32),(59687/100000),cell0717⟩,
⟨(59687/100000),(3/5),cell0718⟩,
⟨(3/5),(121/200),cell0719⟩,
⟨(121/200),(61/100),cell0720⟩,
⟨(61/100),(31/50),cell0721⟩,
⟨(31/50),(63/100),cell0722⟩,
⟨(63/100),(16/25),cell0723⟩,
⟨(16/25),(33/50),cell0724⟩,
⟨(33/50),(17/25),cell0725⟩,
⟨(17/25),(37/50),cell0726⟩,
⟨(37/50),(4/5),cell0727⟩,
⟨(4/5),(1/1),cell0728⟩]⟩
theorem band041_valid : ∀c∈band041.value,c.value.Valid := by
  simp only [band041, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0674_valid,cell0675_valid,cell0676_valid,cell0677_valid,cell0678_valid,cell0679_valid,cell0680_valid,cell0681_valid,cell0682_valid,cell0683_valid,cell0684_valid,cell0685_valid,cell0686_valid,cell0687_valid,cell0688_valid,cell0689_valid,cell0690_valid,cell0691_valid,cell0692_valid,cell0693_valid,cell0694_valid,cell0695_valid,cell0696_valid,cell0697_valid,cell0698_valid,cell0699_valid,cell0700_valid,cell0701_valid,cell0702_valid,cell0703_valid,cell0704_valid,cell0705_valid,cell0706_valid,cell0707_valid,cell0708_valid,cell0709_valid,cell0710_valid,cell0711_valid,cell0712_valid,cell0713_valid,cell0714_valid,cell0715_valid,cell0716_valid,cell0717_valid,cell0718_valid,cell0719_valid,cell0720_valid,cell0721_valid,cell0722_valid,cell0723_valid,cell0724_valid,cell0725_valid,cell0726_valid,cell0727_valid,cell0728_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

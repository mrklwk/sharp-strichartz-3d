module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch033
import all Strichartz.RadialCell30Batch033
public import Strichartz.RadialCell30Batch034
import all Strichartz.RadialCell30Batch034
public import Strichartz.RadialCell30Batch035
import all Strichartz.RadialCell30Batch035
public import Strichartz.RadialCell30Batch036
import all Strichartz.RadialCell30Batch036
public import Strichartz.RadialCell30Batch037
import all Strichartz.RadialCell30Batch037
public import Strichartz.RadialCell30Batch038
import all Strichartz.RadialCell30Batch038
public import Strichartz.RadialCell30Batch039
import all Strichartz.RadialCell30Batch039
public import Strichartz.RadialCell30Batch040
import all Strichartz.RadialCell30Batch040
public import Strichartz.RadialCell30Batch041
import all Strichartz.RadialCell30Batch041
public import Strichartz.RadialCell30Batch042
import all Strichartz.RadialCell30Batch042

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band036 : CellBand := ⟨(9/25),(91/250),[
⟨(0/1),(41/100),cell0330⟩,
⟨(41/100),(87/200),cell0331⟩,
⟨(87/200),(179/400),cell0332⟩,
⟨(179/400),(23/50),cell0333⟩,
⟨(23/50),(47/100),cell0334⟩,
⟨(47/100),(12/25),cell0335⟩,
⟨(12/25),(97/200),cell0336⟩,
⟨(97/200),(49/100),cell0337⟩,
⟨(49/100),(99/200),cell0338⟩,
⟨(99/200),(199/400),cell0339⟩,
⟨(199/400),(1/2),cell0340⟩,
⟨(1/2),(12539/25000),cell0341⟩,
⟨(12539/25000),(6289/12500),cell0342⟩,
⟨(6289/12500),(12617/25000),cell0343⟩,
⟨(12617/25000),(81/160),cell0344⟩,
⟨(81/160),(50781/100000),cell0345⟩,
⟨(50781/100000),(50937/100000),cell0346⟩,
⟨(50937/100000),(51093/100000),cell0347⟩,
⟨(51093/100000),(41/80),cell0348⟩,
⟨(41/80),(25781/50000),cell0349⟩,
⟨(25781/50000),(83/160),cell0350⟩,
⟨(83/160),(52187/100000),cell0351⟩,
⟨(52187/100000),(21/40),cell0352⟩,
⟨(21/40),(3291/6250),cell0353⟩,
⟨(3291/6250),(13203/25000),cell0354⟩,
⟨(13203/25000),(6621/12500),cell0355⟩,
⟨(6621/12500),(17/32),cell0356⟩,
⟨(17/32),(53281/100000),cell0357⟩,
⟨(53281/100000),(53437/100000),cell0358⟩,
⟨(53437/100000),(53593/100000),cell0359⟩,
⟨(53593/100000),(43/80),cell0360⟩,
⟨(43/80),(26953/50000),cell0361⟩,
⟨(26953/50000),(27031/50000),cell0362⟩,
⟨(27031/50000),(2707/5000),cell0363⟩,
⟨(2707/5000),(27109/50000),cell0364⟩,
⟨(27109/50000),(6787/12500),cell0365⟩,
⟨(6787/12500),(87/160),cell0366⟩,
⟨(87/160),(54453/100000),cell0367⟩,
⟨(54453/100000),(54531/100000),cell0368⟩,
⟨(54531/100000),(5457/10000),cell0369⟩,
⟨(5457/10000),(54609/100000),cell0370⟩,
⟨(54609/100000),(6831/12500),cell0371⟩,
⟨(6831/12500),(54687/100000),cell0372⟩,
⟨(54687/100000),(27363/50000),cell0373⟩,
⟨(27363/50000),(10953/20000),cell0374⟩,
⟨(10953/20000),(13701/25000),cell0375⟩,
⟨(13701/25000),(54843/100000),cell0376⟩,
⟨(54843/100000),(27441/50000),cell0377⟩,
⟨(27441/50000),(54921/100000),cell0378⟩,
⟨(54921/100000),(2747/5000),cell0379⟩,
⟨(2747/5000),(687/1250),cell0380⟩,
⟨(687/1250),(2749/5000),cell0381⟩,
⟨(2749/5000),(11/20),cell0382⟩,
⟨(11/20),(55039/100000),cell0383⟩,
⟨(55039/100000),(27539/50000),cell0384⟩,
⟨(27539/50000),(55117/100000),cell0385⟩,
⟨(55117/100000),(13789/25000),cell0386⟩,
⟨(13789/25000),(27617/50000),cell0387⟩,
⟨(27617/50000),(3457/6250),cell0388⟩,
⟨(3457/6250),(5539/10000),cell0389⟩,
⟨(5539/10000),(13867/25000),cell0390⟩,
⟨(13867/25000),(89/160),cell0391⟩,
⟨(89/160),(55781/100000),cell0392⟩,
⟨(55781/100000),(55937/100000),cell0393⟩,
⟨(55937/100000),(56093/100000),cell0394⟩,
⟨(56093/100000),(9/16),cell0395⟩,
⟨(9/16),(28203/50000),cell0396⟩,
⟨(28203/50000),(28281/50000),cell0397⟩,
⟨(28281/50000),(91/160),cell0398⟩,
⟨(91/160),(57187/100000),cell0399⟩,
⟨(57187/100000),(23/40),cell0400⟩,
⟨(23/40),(14453/25000),cell0401⟩,
⟨(14453/25000),(93/160),cell0402⟩,
⟨(93/160),(58437/100000),cell0403⟩,
⟨(58437/100000),(47/80),cell0404⟩,
⟨(47/80),(29531/50000),cell0405⟩,
⟨(29531/50000),(19/32),cell0406⟩,
⟨(19/32),(59687/100000),cell0407⟩,
⟨(59687/100000),(3/5),cell0408⟩,
⟨(3/5),(241/400),cell0409⟩,
⟨(241/400),(121/200),cell0410⟩,
⟨(121/200),(61/100),cell0411⟩,
⟨(61/100),(123/200),cell0412⟩,
⟨(123/200),(31/50),cell0413⟩,
⟨(31/50),(63/100),cell0414⟩,
⟨(63/100),(16/25),cell0415⟩,
⟨(16/25),(13/20),cell0416⟩,
⟨(13/20),(33/50),cell0417⟩,
⟨(33/50),(17/25),cell0418⟩,
⟨(17/25),(37/50),cell0419⟩,
⟨(37/50),(4/5),cell0420⟩,
⟨(4/5),(1/1),cell0421⟩]⟩
theorem band036_valid : ∀c∈band036.value,c.value.Valid := by
  simp only [band036, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0330_valid,cell0331_valid,cell0332_valid,cell0333_valid,cell0334_valid,cell0335_valid,cell0336_valid,cell0337_valid,cell0338_valid,cell0339_valid,cell0340_valid,cell0341_valid,cell0342_valid,cell0343_valid,cell0344_valid,cell0345_valid,cell0346_valid,cell0347_valid,cell0348_valid,cell0349_valid,cell0350_valid,cell0351_valid,cell0352_valid,cell0353_valid,cell0354_valid,cell0355_valid,cell0356_valid,cell0357_valid,cell0358_valid,cell0359_valid,cell0360_valid,cell0361_valid,cell0362_valid,cell0363_valid,cell0364_valid,cell0365_valid,cell0366_valid,cell0367_valid,cell0368_valid,cell0369_valid,cell0370_valid,cell0371_valid,cell0372_valid,cell0373_valid,cell0374_valid,cell0375_valid,cell0376_valid,cell0377_valid,cell0378_valid,cell0379_valid,cell0380_valid,cell0381_valid,cell0382_valid,cell0383_valid,cell0384_valid,cell0385_valid,cell0386_valid,cell0387_valid,cell0388_valid,cell0389_valid,cell0390_valid,cell0391_valid,cell0392_valid,cell0393_valid,cell0394_valid,cell0395_valid,cell0396_valid,cell0397_valid,cell0398_valid,cell0399_valid,cell0400_valid,cell0401_valid,cell0402_valid,cell0403_valid,cell0404_valid,cell0405_valid,cell0406_valid,cell0407_valid,cell0408_valid,cell0409_valid,cell0410_valid,cell0411_valid,cell0412_valid,cell0413_valid,cell0414_valid,cell0415_valid,cell0416_valid,cell0417_valid,cell0418_valid,cell0419_valid,cell0420_valid,cell0421_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

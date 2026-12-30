module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch088
import all Strichartz.RadialCell30Batch088
public import Strichartz.RadialCell30Batch089
import all Strichartz.RadialCell30Batch089
public import Strichartz.RadialCell30Batch090
import all Strichartz.RadialCell30Batch090
public import Strichartz.RadialCell30Batch091
import all Strichartz.RadialCell30Batch091
public import Strichartz.RadialCell30Batch092
import all Strichartz.RadialCell30Batch092
public import Strichartz.RadialCell30Batch093
import all Strichartz.RadialCell30Batch093

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band045 : CellBand := ⟨(99/250),(2/5),[
⟨(0/1),(41/200),cell0885⟩,
⟨(41/200),(41/100),cell0886⟩,
⟨(41/100),(87/200),cell0887⟩,
⟨(87/200),(179/400),cell0888⟩,
⟨(179/400),(23/50),cell0889⟩,
⟨(23/50),(47/100),cell0890⟩,
⟨(47/100),(19/40),cell0891⟩,
⟨(19/40),(12/25),cell0892⟩,
⟨(12/25),(97/200),cell0893⟩,
⟨(97/200),(49/100),cell0894⟩,
⟨(49/100),(99/200),cell0895⟩,
⟨(99/200),(199/400),cell0896⟩,
⟨(199/400),(1/2),cell0897⟩,
⟨(1/2),(6289/12500),cell0898⟩,
⟨(6289/12500),(81/160),cell0899⟩,
⟨(81/160),(50937/100000),cell0900⟩,
⟨(50937/100000),(41/80),cell0901⟩,
⟨(41/80),(25781/50000),cell0902⟩,
⟨(25781/50000),(83/160),cell0903⟩,
⟨(83/160),(52187/100000),cell0904⟩,
⟨(52187/100000),(21/40),cell0905⟩,
⟨(21/40),(13203/25000),cell0906⟩,
⟨(13203/25000),(17/32),cell0907⟩,
⟨(17/32),(53437/100000),cell0908⟩,
⟨(53437/100000),(43/80),cell0909⟩,
⟨(43/80),(27031/50000),cell0910⟩,
⟨(27031/50000),(27109/50000),cell0911⟩,
⟨(27109/50000),(87/160),cell0912⟩,
⟨(87/160),(54531/100000),cell0913⟩,
⟨(54531/100000),(54687/100000),cell0914⟩,
⟨(54687/100000),(54843/100000),cell0915⟩,
⟨(54843/100000),(11/20),cell0916⟩,
⟨(11/20),(13789/25000),cell0917⟩,
⟨(13789/25000),(3457/6250),cell0918⟩,
⟨(3457/6250),(89/160),cell0919⟩,
⟨(89/160),(55937/100000),cell0920⟩,
⟨(55937/100000),(9/16),cell0921⟩,
⟨(9/16),(28281/50000),cell0922⟩,
⟨(28281/50000),(91/160),cell0923⟩,
⟨(91/160),(23/40),cell0924⟩,
⟨(23/40),(93/160),cell0925⟩,
⟨(93/160),(47/80),cell0926⟩,
⟨(47/80),(19/32),cell0927⟩,
⟨(19/32),(3/5),cell0928⟩,
⟨(3/5),(61/100),cell0929⟩,
⟨(61/100),(31/50),cell0930⟩,
⟨(31/50),(16/25),cell0931⟩,
⟨(16/25),(33/50),cell0932⟩,
⟨(33/50),(17/25),cell0933⟩,
⟨(17/25),(37/50),cell0934⟩,
⟨(37/50),(4/5),cell0935⟩,
⟨(4/5),(1/1),cell0936⟩]⟩
theorem band045_valid : ∀c∈band045.value,c.value.Valid := by
  simp only [band045, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0885_valid,cell0886_valid,cell0887_valid,cell0888_valid,cell0889_valid,cell0890_valid,cell0891_valid,cell0892_valid,cell0893_valid,cell0894_valid,cell0895_valid,cell0896_valid,cell0897_valid,cell0898_valid,cell0899_valid,cell0900_valid,cell0901_valid,cell0902_valid,cell0903_valid,cell0904_valid,cell0905_valid,cell0906_valid,cell0907_valid,cell0908_valid,cell0909_valid,cell0910_valid,cell0911_valid,cell0912_valid,cell0913_valid,cell0914_valid,cell0915_valid,cell0916_valid,cell0917_valid,cell0918_valid,cell0919_valid,cell0920_valid,cell0921_valid,cell0922_valid,cell0923_valid,cell0924_valid,cell0925_valid,cell0926_valid,cell0927_valid,cell0928_valid,cell0929_valid,cell0930_valid,cell0931_valid,cell0932_valid,cell0933_valid,cell0934_valid,cell0935_valid,cell0936_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

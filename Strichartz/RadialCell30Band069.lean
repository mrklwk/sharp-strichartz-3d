module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch184
import all Strichartz.RadialCell30Batch184
public import Strichartz.RadialCell30Batch185
import all Strichartz.RadialCell30Batch185
public import Strichartz.RadialCell30Batch186
import all Strichartz.RadialCell30Batch186
public import Strichartz.RadialCell30Batch187
import all Strichartz.RadialCell30Batch187

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band069 : CellBand := ⟨(123/250),(62/125),[
⟨(0/1),(41/200),cell1841⟩,
⟨(41/200),(123/400),cell1842⟩,
⟨(123/400),(287/800),cell1843⟩,
⟨(287/800),(41/100),cell1844⟩,
⟨(41/100),(169/400),cell1845⟩,
⟨(169/400),(87/200),cell1846⟩,
⟨(87/200),(179/400),cell1847⟩,
⟨(179/400),(363/800),cell1848⟩,
⟨(363/800),(23/50),cell1849⟩,
⟨(23/50),(93/200),cell1850⟩,
⟨(93/200),(47/100),cell1851⟩,
⟨(47/100),(19/40),cell1852⟩,
⟨(19/40),(12/25),cell1853⟩,
⟨(12/25),(97/200),cell1854⟩,
⟨(97/200),(49/100),cell1855⟩,
⟨(49/100),(99/200),cell1856⟩,
⟨(99/200),(1/2),cell1857⟩,
⟨(1/2),(6289/12500),cell1858⟩,
⟨(6289/12500),(81/160),cell1859⟩,
⟨(81/160),(41/80),cell1860⟩,
⟨(41/80),(83/160),cell1861⟩,
⟨(83/160),(21/40),cell1862⟩,
⟨(21/40),(17/32),cell1863⟩,
⟨(17/32),(43/80),cell1864⟩,
⟨(43/80),(87/160),cell1865⟩,
⟨(87/160),(54687/100000),cell1866⟩,
⟨(54687/100000),(11/20),cell1867⟩,
⟨(11/20),(89/160),cell1868⟩,
⟨(89/160),(9/16),cell1869⟩,
⟨(9/16),(91/160),cell1870⟩,
⟨(91/160),(23/40),cell1871⟩,
⟨(23/40),(47/80),cell1872⟩,
⟨(47/80),(3/5),cell1873⟩,
⟨(3/5),(31/50),cell1874⟩,
⟨(31/50),(16/25),cell1875⟩,
⟨(16/25),(17/25),cell1876⟩,
⟨(17/25),(4/5),cell1877⟩,
⟨(4/5),(1/1),cell1878⟩]⟩
theorem band069_valid : ∀c∈band069.value,c.value.Valid := by
  simp only [band069, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1841_valid,cell1842_valid,cell1843_valid,cell1844_valid,cell1845_valid,cell1846_valid,cell1847_valid,cell1848_valid,cell1849_valid,cell1850_valid,cell1851_valid,cell1852_valid,cell1853_valid,cell1854_valid,cell1855_valid,cell1856_valid,cell1857_valid,cell1858_valid,cell1859_valid,cell1860_valid,cell1861_valid,cell1862_valid,cell1863_valid,cell1864_valid,cell1865_valid,cell1866_valid,cell1867_valid,cell1868_valid,cell1869_valid,cell1870_valid,cell1871_valid,cell1872_valid,cell1873_valid,cell1874_valid,cell1875_valid,cell1876_valid,cell1877_valid,cell1878_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

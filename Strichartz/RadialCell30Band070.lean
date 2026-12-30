module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch187
import all Strichartz.RadialCell30Batch187
public import Strichartz.RadialCell30Batch188
import all Strichartz.RadialCell30Batch188
public import Strichartz.RadialCell30Batch189
import all Strichartz.RadialCell30Batch189
public import Strichartz.RadialCell30Batch190
import all Strichartz.RadialCell30Batch190
public import Strichartz.RadialCell30Batch191
import all Strichartz.RadialCell30Batch191

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band070 : CellBand := ⟨(62/125),(1/2),[
⟨(0/1),(41/200),cell1879⟩,
⟨(41/200),(123/400),cell1880⟩,
⟨(123/400),(287/800),cell1881⟩,
⟨(287/800),(41/100),cell1882⟩,
⟨(41/100),(169/400),cell1883⟩,
⟨(169/400),(87/200),cell1884⟩,
⟨(87/200),(179/400),cell1885⟩,
⟨(179/400),(363/800),cell1886⟩,
⟨(363/800),(23/50),cell1887⟩,
⟨(23/50),(93/200),cell1888⟩,
⟨(93/200),(47/100),cell1889⟩,
⟨(47/100),(19/40),cell1890⟩,
⟨(19/40),(12/25),cell1891⟩,
⟨(12/25),(97/200),cell1892⟩,
⟨(97/200),(49/100),cell1893⟩,
⟨(49/100),(99/200),cell1894⟩,
⟨(99/200),(1/2),cell1895⟩,
⟨(1/2),(6289/12500),cell1896⟩,
⟨(6289/12500),(81/160),cell1897⟩,
⟨(81/160),(50937/100000),cell1898⟩,
⟨(50937/100000),(41/80),cell1899⟩,
⟨(41/80),(83/160),cell1900⟩,
⟨(83/160),(21/40),cell1901⟩,
⟨(21/40),(17/32),cell1902⟩,
⟨(17/32),(43/80),cell1903⟩,
⟨(43/80),(27031/50000),cell1904⟩,
⟨(27031/50000),(87/160),cell1905⟩,
⟨(87/160),(54687/100000),cell1906⟩,
⟨(54687/100000),(11/20),cell1907⟩,
⟨(11/20),(89/160),cell1908⟩,
⟨(89/160),(9/16),cell1909⟩,
⟨(9/16),(91/160),cell1910⟩,
⟨(91/160),(23/40),cell1911⟩,
⟨(23/40),(47/80),cell1912⟩,
⟨(47/80),(3/5),cell1913⟩,
⟨(3/5),(31/50),cell1914⟩,
⟨(31/50),(16/25),cell1915⟩,
⟨(16/25),(17/25),cell1916⟩,
⟨(17/25),(4/5),cell1917⟩,
⟨(4/5),(1/1),cell1918⟩]⟩
theorem band070_valid : ∀c∈band070.value,c.value.Valid := by
  simp only [band070, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1879_valid,cell1880_valid,cell1881_valid,cell1882_valid,cell1883_valid,cell1884_valid,cell1885_valid,cell1886_valid,cell1887_valid,cell1888_valid,cell1889_valid,cell1890_valid,cell1891_valid,cell1892_valid,cell1893_valid,cell1894_valid,cell1895_valid,cell1896_valid,cell1897_valid,cell1898_valid,cell1899_valid,cell1900_valid,cell1901_valid,cell1902_valid,cell1903_valid,cell1904_valid,cell1905_valid,cell1906_valid,cell1907_valid,cell1908_valid,cell1909_valid,cell1910_valid,cell1911_valid,cell1912_valid,cell1913_valid,cell1914_valid,cell1915_valid,cell1916_valid,cell1917_valid,cell1918_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

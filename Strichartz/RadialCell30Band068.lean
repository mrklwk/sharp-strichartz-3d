module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch180
import all Strichartz.RadialCell30Batch180
public import Strichartz.RadialCell30Batch181
import all Strichartz.RadialCell30Batch181
public import Strichartz.RadialCell30Batch182
import all Strichartz.RadialCell30Batch182
public import Strichartz.RadialCell30Batch183
import all Strichartz.RadialCell30Batch183
public import Strichartz.RadialCell30Batch184
import all Strichartz.RadialCell30Batch184

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band068 : CellBand := ⟨(61/125),(123/250),[
⟨(0/1),(41/200),cell1807⟩,
⟨(41/200),(123/400),cell1808⟩,
⟨(123/400),(287/800),cell1809⟩,
⟨(287/800),(41/100),cell1810⟩,
⟨(41/100),(169/400),cell1811⟩,
⟨(169/400),(87/200),cell1812⟩,
⟨(87/200),(179/400),cell1813⟩,
⟨(179/400),(363/800),cell1814⟩,
⟨(363/800),(23/50),cell1815⟩,
⟨(23/50),(47/100),cell1816⟩,
⟨(47/100),(19/40),cell1817⟩,
⟨(19/40),(12/25),cell1818⟩,
⟨(12/25),(97/200),cell1819⟩,
⟨(97/200),(49/100),cell1820⟩,
⟨(49/100),(99/200),cell1821⟩,
⟨(99/200),(1/2),cell1822⟩,
⟨(1/2),(81/160),cell1823⟩,
⟨(81/160),(41/80),cell1824⟩,
⟨(41/80),(83/160),cell1825⟩,
⟨(83/160),(21/40),cell1826⟩,
⟨(21/40),(17/32),cell1827⟩,
⟨(17/32),(43/80),cell1828⟩,
⟨(43/80),(87/160),cell1829⟩,
⟨(87/160),(11/20),cell1830⟩,
⟨(11/20),(89/160),cell1831⟩,
⟨(89/160),(9/16),cell1832⟩,
⟨(9/16),(23/40),cell1833⟩,
⟨(23/40),(47/80),cell1834⟩,
⟨(47/80),(3/5),cell1835⟩,
⟨(3/5),(31/50),cell1836⟩,
⟨(31/50),(16/25),cell1837⟩,
⟨(16/25),(17/25),cell1838⟩,
⟨(17/25),(4/5),cell1839⟩,
⟨(4/5),(1/1),cell1840⟩]⟩
theorem band068_valid : ∀c∈band068.value,c.value.Valid := by
  simp only [band068, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1807_valid,cell1808_valid,cell1809_valid,cell1810_valid,cell1811_valid,cell1812_valid,cell1813_valid,cell1814_valid,cell1815_valid,cell1816_valid,cell1817_valid,cell1818_valid,cell1819_valid,cell1820_valid,cell1821_valid,cell1822_valid,cell1823_valid,cell1824_valid,cell1825_valid,cell1826_valid,cell1827_valid,cell1828_valid,cell1829_valid,cell1830_valid,cell1831_valid,cell1832_valid,cell1833_valid,cell1834_valid,cell1835_valid,cell1836_valid,cell1837_valid,cell1838_valid,cell1839_valid,cell1840_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

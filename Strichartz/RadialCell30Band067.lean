module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch177
import all Strichartz.RadialCell30Batch177
public import Strichartz.RadialCell30Batch178
import all Strichartz.RadialCell30Batch178
public import Strichartz.RadialCell30Batch179
import all Strichartz.RadialCell30Batch179
public import Strichartz.RadialCell30Batch180
import all Strichartz.RadialCell30Batch180

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band067 : CellBand := ⟨(121/250),(61/125),[
⟨(0/1),(1281/50000),cell1771⟩,
⟨(1281/50000),(41/800),cell1772⟩,
⟨(41/800),(41/400),cell1773⟩,
⟨(41/400),(41/200),cell1774⟩,
⟨(41/200),(123/400),cell1775⟩,
⟨(123/400),(287/800),cell1776⟩,
⟨(287/800),(41/100),cell1777⟩,
⟨(41/100),(87/200),cell1778⟩,
⟨(87/200),(179/400),cell1779⟩,
⟨(179/400),(363/800),cell1780⟩,
⟨(363/800),(23/50),cell1781⟩,
⟨(23/50),(47/100),cell1782⟩,
⟨(47/100),(12/25),cell1783⟩,
⟨(12/25),(97/200),cell1784⟩,
⟨(97/200),(49/100),cell1785⟩,
⟨(49/100),(99/200),cell1786⟩,
⟨(99/200),(1/2),cell1787⟩,
⟨(1/2),(81/160),cell1788⟩,
⟨(81/160),(41/80),cell1789⟩,
⟨(41/80),(83/160),cell1790⟩,
⟨(83/160),(21/40),cell1791⟩,
⟨(21/40),(17/32),cell1792⟩,
⟨(17/32),(43/80),cell1793⟩,
⟨(43/80),(87/160),cell1794⟩,
⟨(87/160),(54687/100000),cell1795⟩,
⟨(54687/100000),(11/20),cell1796⟩,
⟨(11/20),(89/160),cell1797⟩,
⟨(89/160),(9/16),cell1798⟩,
⟨(9/16),(23/40),cell1799⟩,
⟨(23/40),(47/80),cell1800⟩,
⟨(47/80),(3/5),cell1801⟩,
⟨(3/5),(31/50),cell1802⟩,
⟨(31/50),(16/25),cell1803⟩,
⟨(16/25),(17/25),cell1804⟩,
⟨(17/25),(4/5),cell1805⟩,
⟨(4/5),(1/1),cell1806⟩]⟩
theorem band067_valid : ∀c∈band067.value,c.value.Valid := by
  simp only [band067, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1771_valid,cell1772_valid,cell1773_valid,cell1774_valid,cell1775_valid,cell1776_valid,cell1777_valid,cell1778_valid,cell1779_valid,cell1780_valid,cell1781_valid,cell1782_valid,cell1783_valid,cell1784_valid,cell1785_valid,cell1786_valid,cell1787_valid,cell1788_valid,cell1789_valid,cell1790_valid,cell1791_valid,cell1792_valid,cell1793_valid,cell1794_valid,cell1795_valid,cell1796_valid,cell1797_valid,cell1798_valid,cell1799_valid,cell1800_valid,cell1801_valid,cell1802_valid,cell1803_valid,cell1804_valid,cell1805_valid,cell1806_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch167
import all Strichartz.RadialCell30Batch167
public import Strichartz.RadialCell30Batch168
import all Strichartz.RadialCell30Batch168
public import Strichartz.RadialCell30Batch169
import all Strichartz.RadialCell30Batch169
public import Strichartz.RadialCell30Batch170
import all Strichartz.RadialCell30Batch170

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band064 : CellBand := ⟨(59/125),(119/250),[
⟨(0/1),(41/400),cell1674⟩,
⟨(41/400),(41/200),cell1675⟩,
⟨(41/200),(123/400),cell1676⟩,
⟨(123/400),(287/800),cell1677⟩,
⟨(287/800),(41/100),cell1678⟩,
⟨(41/100),(87/200),cell1679⟩,
⟨(87/200),(179/400),cell1680⟩,
⟨(179/400),(23/50),cell1681⟩,
⟨(23/50),(47/100),cell1682⟩,
⟨(47/100),(12/25),cell1683⟩,
⟨(12/25),(49/100),cell1684⟩,
⟨(49/100),(99/200),cell1685⟩,
⟨(99/200),(1/2),cell1686⟩,
⟨(1/2),(81/160),cell1687⟩,
⟨(81/160),(41/80),cell1688⟩,
⟨(41/80),(83/160),cell1689⟩,
⟨(83/160),(21/40),cell1690⟩,
⟨(21/40),(17/32),cell1691⟩,
⟨(17/32),(43/80),cell1692⟩,
⟨(43/80),(87/160),cell1693⟩,
⟨(87/160),(11/20),cell1694⟩,
⟨(11/20),(9/16),cell1695⟩,
⟨(9/16),(23/40),cell1696⟩,
⟨(23/40),(47/80),cell1697⟩,
⟨(47/80),(3/5),cell1698⟩,
⟨(3/5),(31/50),cell1699⟩,
⟨(31/50),(16/25),cell1700⟩,
⟨(16/25),(17/25),cell1701⟩,
⟨(17/25),(4/5),cell1702⟩,
⟨(4/5),(1/1),cell1703⟩]⟩
theorem band064_valid : ∀c∈band064.value,c.value.Valid := by
  simp only [band064, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1674_valid,cell1675_valid,cell1676_valid,cell1677_valid,cell1678_valid,cell1679_valid,cell1680_valid,cell1681_valid,cell1682_valid,cell1683_valid,cell1684_valid,cell1685_valid,cell1686_valid,cell1687_valid,cell1688_valid,cell1689_valid,cell1690_valid,cell1691_valid,cell1692_valid,cell1693_valid,cell1694_valid,cell1695_valid,cell1696_valid,cell1697_valid,cell1698_valid,cell1699_valid,cell1700_valid,cell1701_valid,cell1702_valid,cell1703_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

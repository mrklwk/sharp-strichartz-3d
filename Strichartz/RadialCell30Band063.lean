module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch164
import all Strichartz.RadialCell30Batch164
public import Strichartz.RadialCell30Batch165
import all Strichartz.RadialCell30Batch165
public import Strichartz.RadialCell30Batch166
import all Strichartz.RadialCell30Batch166
public import Strichartz.RadialCell30Batch167
import all Strichartz.RadialCell30Batch167

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band063 : CellBand := ⟨(117/250),(59/125),[
⟨(0/1),(41/400),cell1644⟩,
⟨(41/400),(41/200),cell1645⟩,
⟨(41/200),(123/400),cell1646⟩,
⟨(123/400),(287/800),cell1647⟩,
⟨(287/800),(41/100),cell1648⟩,
⟨(41/100),(87/200),cell1649⟩,
⟨(87/200),(179/400),cell1650⟩,
⟨(179/400),(23/50),cell1651⟩,
⟨(23/50),(47/100),cell1652⟩,
⟨(47/100),(12/25),cell1653⟩,
⟨(12/25),(49/100),cell1654⟩,
⟨(49/100),(99/200),cell1655⟩,
⟨(99/200),(1/2),cell1656⟩,
⟨(1/2),(81/160),cell1657⟩,
⟨(81/160),(41/80),cell1658⟩,
⟨(41/80),(83/160),cell1659⟩,
⟨(83/160),(21/40),cell1660⟩,
⟨(21/40),(17/32),cell1661⟩,
⟨(17/32),(43/80),cell1662⟩,
⟨(43/80),(87/160),cell1663⟩,
⟨(87/160),(11/20),cell1664⟩,
⟨(11/20),(9/16),cell1665⟩,
⟨(9/16),(23/40),cell1666⟩,
⟨(23/40),(47/80),cell1667⟩,
⟨(47/80),(3/5),cell1668⟩,
⟨(3/5),(31/50),cell1669⟩,
⟨(31/50),(16/25),cell1670⟩,
⟨(16/25),(17/25),cell1671⟩,
⟨(17/25),(4/5),cell1672⟩,
⟨(4/5),(1/1),cell1673⟩]⟩
theorem band063_valid : ∀c∈band063.value,c.value.Valid := by
  simp only [band063, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1644_valid,cell1645_valid,cell1646_valid,cell1647_valid,cell1648_valid,cell1649_valid,cell1650_valid,cell1651_valid,cell1652_valid,cell1653_valid,cell1654_valid,cell1655_valid,cell1656_valid,cell1657_valid,cell1658_valid,cell1659_valid,cell1660_valid,cell1661_valid,cell1662_valid,cell1663_valid,cell1664_valid,cell1665_valid,cell1666_valid,cell1667_valid,cell1668_valid,cell1669_valid,cell1670_valid,cell1671_valid,cell1672_valid,cell1673_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch158
import all Strichartz.RadialCell30Batch158
public import Strichartz.RadialCell30Batch159
import all Strichartz.RadialCell30Batch159
public import Strichartz.RadialCell30Batch160
import all Strichartz.RadialCell30Batch160
public import Strichartz.RadialCell30Batch161
import all Strichartz.RadialCell30Batch161

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band061 : CellBand := ⟨(23/50),(58/125),[
⟨(0/1),(41/400),cell1584⟩,
⟨(41/400),(41/200),cell1585⟩,
⟨(41/200),(123/400),cell1586⟩,
⟨(123/400),(287/800),cell1587⟩,
⟨(287/800),(41/100),cell1588⟩,
⟨(41/100),(87/200),cell1589⟩,
⟨(87/200),(179/400),cell1590⟩,
⟨(179/400),(23/50),cell1591⟩,
⟨(23/50),(47/100),cell1592⟩,
⟨(47/100),(12/25),cell1593⟩,
⟨(12/25),(49/100),cell1594⟩,
⟨(49/100),(99/200),cell1595⟩,
⟨(99/200),(1/2),cell1596⟩,
⟨(1/2),(81/160),cell1597⟩,
⟨(81/160),(41/80),cell1598⟩,
⟨(41/80),(83/160),cell1599⟩,
⟨(83/160),(21/40),cell1600⟩,
⟨(21/40),(17/32),cell1601⟩,
⟨(17/32),(43/80),cell1602⟩,
⟨(43/80),(87/160),cell1603⟩,
⟨(87/160),(11/20),cell1604⟩,
⟨(11/20),(9/16),cell1605⟩,
⟨(9/16),(23/40),cell1606⟩,
⟨(23/40),(47/80),cell1607⟩,
⟨(47/80),(3/5),cell1608⟩,
⟨(3/5),(31/50),cell1609⟩,
⟨(31/50),(16/25),cell1610⟩,
⟨(16/25),(17/25),cell1611⟩,
⟨(17/25),(4/5),cell1612⟩,
⟨(4/5),(1/1),cell1613⟩]⟩
theorem band061_valid : ∀c∈band061.value,c.value.Valid := by
  simp only [band061, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1584_valid,cell1585_valid,cell1586_valid,cell1587_valid,cell1588_valid,cell1589_valid,cell1590_valid,cell1591_valid,cell1592_valid,cell1593_valid,cell1594_valid,cell1595_valid,cell1596_valid,cell1597_valid,cell1598_valid,cell1599_valid,cell1600_valid,cell1601_valid,cell1602_valid,cell1603_valid,cell1604_valid,cell1605_valid,cell1606_valid,cell1607_valid,cell1608_valid,cell1609_valid,cell1610_valid,cell1611_valid,cell1612_valid,cell1613_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

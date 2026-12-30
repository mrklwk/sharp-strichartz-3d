module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch162
import all Strichartz.RadialEndpoint30NormBatch162
public import Strichartz.RadialAssembly30TimeBatch162
import all Strichartz.RadialAssembly30TimeBatch162

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1620 : CellCertificate := {
  arc := arc012
  norm := norm1620
  time := time1620
  geometry := ⟨(179/400),(640099/1000000),(96189/100000),(877643/1000000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1620_valid : cell1620.Valid where
  arc := arc012_valid
  norm := norm1620_valid
  time := time1620_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1621 : CellCertificate := {
  arc := arc014
  norm := norm1621
  time := time1621
  geometry := ⟨(23/50),(640099/1000000),(96189/100000),(877643/1000000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1621_valid : cell1621.Valid where
  arc := arc014_valid
  norm := norm1621_valid
  time := time1621_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1622 : CellCertificate := {
  arc := arc017
  norm := norm1622
  time := time1622
  geometry := ⟨(47/100),(362021/500000),(11981/12500),(220047/250000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1622_valid : cell1622.Valid where
  arc := arc017_valid
  norm := norm1622_valid
  time := time1622_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1623 : CellCertificate := {
  arc := arc019
  norm := norm1623
  time := time1623
  geometry := ⟨(12/25),(362021/500000),(11981/12500),(220047/250000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1623_valid : cell1623.Valid where
  arc := arc019_valid
  norm := norm1623_valid
  time := time1623_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1624 : CellCertificate := {
  arc := arc021
  norm := norm1624
  time := time1624
  geometry := ⟨(49/100),(362021/500000),(11981/12500),(220047/250000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1624_valid : cell1624.Valid where
  arc := arc021_valid
  norm := norm1624_valid
  time := time1624_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1625 : CellCertificate := {
  arc := arc023
  norm := norm1625
  time := time1625
  geometry := ⟨(99/200),(362021/500000),(11981/12500),(220047/250000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1625_valid : cell1625.Valid where
  arc := arc023_valid
  norm := norm1625_valid
  time := time1625_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1626 : CellCertificate := {
  arc := arc025
  norm := norm1626
  time := time1626
  geometry := ⟨(1/2),(362021/500000),(11981/12500),(220047/250000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1626_valid : cell1626.Valid where
  arc := arc025_valid
  norm := norm1626_valid
  time := time1626_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1627 : CellCertificate := {
  arc := arc027
  norm := norm1627
  time := time1627
  geometry := ⟨(81/160),(190947/250000),(238587/250000),(880491/1000000)⟩
  tangent := ⟨143730,37209,99554⟩
}
theorem cell1627_valid : cell1627.Valid where
  arc := arc027_valid
  norm := norm1627_valid
  time := time1627_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1628 : CellCertificate := {
  arc := arc031
  norm := norm1628
  time := time1628
  geometry := ⟨(41/80),(190947/250000),(238587/250000),(880491/1000000)⟩
  tangent := ⟨143730,37209,99554⟩
}
theorem cell1628_valid : cell1628.Valid where
  arc := arc031_valid
  norm := norm1628_valid
  time := time1628_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1629 : CellCertificate := {
  arc := arc035
  norm := norm1629
  time := time1629
  geometry := ⟨(83/160),(190947/250000),(238587/250000),(880491/1000000)⟩
  tangent := ⟨143730,37209,99554⟩
}
theorem cell1629_valid : cell1629.Valid where
  arc := arc035_valid
  norm := norm1629_valid
  time := time1629_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

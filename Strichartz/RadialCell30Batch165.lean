module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch165
import all Strichartz.RadialEndpoint30NormBatch165
public import Strichartz.RadialAssembly30TimeBatch165
import all Strichartz.RadialAssembly30TimeBatch165

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1650 : CellCertificate := {
  arc := arc012
  norm := norm1650
  time := time1650
  geometry := ⟨(179/400),(641459/1000000),(962071/1000000),(175629/200000)⟩
  tangent := ⟨137665,34112,102451⟩
}
theorem cell1650_valid : cell1650.Valid where
  arc := arc012_valid
  norm := norm1650_valid
  time := time1650_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1651 : CellCertificate := {
  arc := arc014
  norm := norm1651
  time := time1651
  geometry := ⟨(23/50),(641459/1000000),(962071/1000000),(175629/200000)⟩
  tangent := ⟨137665,34112,102451⟩
}
theorem cell1651_valid : cell1651.Valid where
  arc := arc014_valid
  norm := norm1651_valid
  time := time1651_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1652 : CellCertificate := {
  arc := arc017
  norm := norm1652
  time := time1652
  geometry := ⟨(47/100),(181427/250000),(958363/1000000),(881631/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1652_valid : cell1652.Valid where
  arc := arc017_valid
  norm := norm1652_valid
  time := time1652_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1653 : CellCertificate := {
  arc := arc019
  norm := norm1653
  time := time1653
  geometry := ⟨(12/25),(181427/250000),(958363/1000000),(881631/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1653_valid : cell1653.Valid where
  arc := arc019_valid
  norm := norm1653_valid
  time := time1653_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1654 : CellCertificate := {
  arc := arc021
  norm := norm1654
  time := time1654
  geometry := ⟨(49/100),(181427/250000),(958363/1000000),(881631/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1654_valid : cell1654.Valid where
  arc := arc021_valid
  norm := norm1654_valid
  time := time1654_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1655 : CellCertificate := {
  arc := arc023
  norm := norm1655
  time := time1655
  geometry := ⟨(99/200),(181427/250000),(958363/1000000),(881631/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1655_valid : cell1655.Valid where
  arc := arc023_valid
  norm := norm1655_valid
  time := time1655_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1656 : CellCertificate := {
  arc := arc025
  norm := norm1656
  time := time1656
  geometry := ⟨(1/2),(181427/250000),(958363/1000000),(881631/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1656_valid : cell1656.Valid where
  arc := arc025_valid
  norm := norm1656_valid
  time := time1656_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1657 : CellCertificate := {
  arc := arc027
  norm := norm1657
  time := time1657
  geometry := ⟨(81/160),(382471/500000),(9543/10000),(176343/200000)⟩
  tangent := ⟨144864,37795,99033⟩
}
theorem cell1657_valid : cell1657.Valid where
  arc := arc027_valid
  norm := norm1657_valid
  time := time1657_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1658 : CellCertificate := {
  arc := arc031
  norm := norm1658
  time := time1658
  geometry := ⟨(41/80),(382471/500000),(9543/10000),(176343/200000)⟩
  tangent := ⟨144864,37795,99033⟩
}
theorem cell1658_valid : cell1658.Valid where
  arc := arc031_valid
  norm := norm1658_valid
  time := time1658_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1659 : CellCertificate := {
  arc := arc035
  norm := norm1659
  time := time1659
  geometry := ⟨(83/160),(382471/500000),(9543/10000),(176343/200000)⟩
  tangent := ⟨144864,37795,99033⟩
}
theorem cell1659_valid : cell1659.Valid where
  arc := arc035_valid
  norm := norm1659_valid
  time := time1659_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

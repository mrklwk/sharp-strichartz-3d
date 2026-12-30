module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch164
import all Strichartz.RadialEndpoint30NormBatch164
public import Strichartz.RadialAssembly30TimeBatch164
import all Strichartz.RadialAssembly30TimeBatch164

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1640 : CellCertificate := {
  arc := arc100
  norm := norm1640
  time := time1640
  geometry := ⟨(16/25),(813579/1000000),(236453/250000),(87241/100000)⟩
  tangent := ⟨144051,37375,99405⟩
}
theorem cell1640_valid : cell1640.Valid where
  arc := arc100_valid
  norm := norm1640_valid
  time := time1640_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1641 : CellCertificate := {
  arc := arc102
  norm := norm1641
  time := time1641
  geometry := ⟨(17/25),(813579/1000000),(236453/250000),(87241/100000)⟩
  tangent := ⟨144051,37375,99405⟩
}
theorem cell1641_valid : cell1641.Valid where
  arc := arc102_valid
  norm := norm1641_valid
  time := time1641_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1642 : CellCertificate := {
  arc := arc105
  norm := norm1642
  time := time1642
  geometry := ⟨(4/5),(2666/3125),(468361/500000),(217263/250000)⟩
  tangent := ⟨143138,36904,99828⟩
}
theorem cell1642_valid : cell1642.Valid where
  arc := arc105_valid
  norm := norm1642_valid
  time := time1642_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1643 : CellCertificate := {
  arc := arc107
  norm := norm1643
  time := time1643
  geometry := ⟨1,(69/100),(464207/500000),(214243/250000)⟩
  tangent := ⟨137660,34109,102454⟩
}
theorem cell1643_valid : cell1643.Valid where
  arc := arc107_valid
  norm := norm1643_valid
  time := time1643_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1644 : CellCertificate := {
  arc := arc000
  norm := norm1644
  time := time1644
  geometry := ⟨(41/400),(113613/200000),(481853/500000),(436467/500000)⟩
  tangent := ⟨132249,31411,105199⟩
}
theorem cell1644_valid : cell1644.Valid where
  arc := arc000_valid
  norm := norm1644_valid
  time := time1644_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1645 : CellCertificate := {
  arc := arc003
  norm := norm1645
  time := time1645
  geometry := ⟨(41/200),(113613/200000),(481853/500000),(436467/500000)⟩
  tangent := ⟨132249,31411,105199⟩
}
theorem cell1645_valid : cell1645.Valid where
  arc := arc003_valid
  norm := norm1645_valid
  time := time1645_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1646 : CellCertificate := {
  arc := arc004
  norm := norm1646
  time := time1646
  geometry := ⟨(123/400),(113613/200000),(481853/500000),(436467/500000)⟩
  tangent := ⟨132249,31411,105199⟩
}
theorem cell1646_valid : cell1646.Valid where
  arc := arc004_valid
  norm := norm1646_valid
  time := time1646_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1647 : CellCertificate := {
  arc := arc005
  norm := norm1647
  time := time1647
  geometry := ⟨(287/800),(113613/200000),(481853/500000),(436467/500000)⟩
  tangent := ⟨132249,31411,105199⟩
}
theorem cell1647_valid : cell1647.Valid where
  arc := arc005_valid
  norm := norm1647_valid
  time := time1647_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1648 : CellCertificate := {
  arc := arc006
  norm := norm1648
  time := time1648
  geometry := ⟨(41/100),(113613/200000),(481853/500000),(436467/500000)⟩
  tangent := ⟨132249,31411,105199⟩
}
theorem cell1648_valid : cell1648.Valid where
  arc := arc006_valid
  norm := norm1648_valid
  time := time1648_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1649 : CellCertificate := {
  arc := arc009
  norm := norm1649
  time := time1649
  geometry := ⟨(87/200),(641459/1000000),(962071/1000000),(175629/200000)⟩
  tangent := ⟨137665,34112,102451⟩
}
theorem cell1649_valid : cell1649.Valid where
  arc := arc009_valid
  norm := norm1649_valid
  time := time1649_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

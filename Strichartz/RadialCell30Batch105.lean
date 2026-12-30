module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch105
import all Strichartz.RadialEndpoint30NormBatch105
public import Strichartz.RadialAssembly30TimeBatch105
import all Strichartz.RadialAssembly30TimeBatch105

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1050 : CellCertificate := {
  arc := arc009
  norm := norm1050
  time := time1050
  geometry := ⟨(87/200),(142093/250000),(191977/200000),(875953/1000000)⟩
  tangent := ⟨131184,30886,105762⟩
}
theorem cell1050_valid : cell1050.Valid where
  arc := arc009_valid
  norm := norm1050_valid
  time := time1050_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1051 : CellCertificate := {
  arc := arc012
  norm := norm1051
  time := time1051
  geometry := ⟨(179/400),(142093/250000),(191977/200000),(875953/1000000)⟩
  tangent := ⟨131184,30886,105762⟩
}
theorem cell1051_valid : cell1051.Valid where
  arc := arc012_valid
  norm := norm1051_valid
  time := time1051_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1052 : CellCertificate := {
  arc := arc014
  norm := norm1052
  time := time1052
  geometry := ⟨(23/50),(142093/250000),(191977/200000),(875953/1000000)⟩
  tangent := ⟨131184,30886,105762⟩
}
theorem cell1052_valid : cell1052.Valid where
  arc := arc014_valid
  norm := norm1052_valid
  time := time1052_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1053 : CellCertificate := {
  arc := arc017
  norm := norm1053
  time := time1053
  geometry := ⟨(47/100),(690233/1000000),(96077/100000),(873081/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1053_valid : cell1053.Valid where
  arc := arc017_valid
  norm := norm1053_valid
  time := time1053_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1054 : CellCertificate := {
  arc := arc019
  norm := norm1054
  time := time1054
  geometry := ⟨(19/40),(690233/1000000),(96077/100000),(873081/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1054_valid : cell1054.Valid where
  arc := arc019_valid
  norm := norm1054_valid
  time := time1054_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1055 : CellCertificate := {
  arc := arc020
  norm := norm1055
  time := time1055
  geometry := ⟨(12/25),(690233/1000000),(96077/100000),(873081/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1055_valid : cell1055.Valid where
  arc := arc020_valid
  norm := norm1055_valid
  time := time1055_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1056 : CellCertificate := {
  arc := arc021
  norm := norm1056
  time := time1056
  geometry := ⟨(97/200),(690233/1000000),(96077/100000),(873081/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1056_valid : cell1056.Valid where
  arc := arc021_valid
  norm := norm1056_valid
  time := time1056_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1057 : CellCertificate := {
  arc := arc022
  norm := norm1057
  time := time1057
  geometry := ⟨(49/100),(690233/1000000),(96077/100000),(873081/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1057_valid : cell1057.Valid where
  arc := arc022_valid
  norm := norm1057_valid
  time := time1057_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1058 : CellCertificate := {
  arc := arc023
  norm := norm1058
  time := time1058
  geometry := ⟨(99/200),(690233/1000000),(96077/100000),(873081/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1058_valid : cell1058.Valid where
  arc := arc023_valid
  norm := norm1058_valid
  time := time1058_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1059 : CellCertificate := {
  arc := arc025
  norm := norm1059
  time := time1059
  geometry := ⟨(199/400),(690233/1000000),(96077/100000),(873081/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1059_valid : cell1059.Valid where
  arc := arc025_valid
  norm := norm1059_valid
  time := time1059_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

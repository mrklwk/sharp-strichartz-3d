module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch097
import all Strichartz.RadialEndpoint30NormBatch097
public import Strichartz.RadialAssembly30TimeBatch097
import all Strichartz.RadialAssembly30TimeBatch097

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0970 : CellCertificate := {
  arc := arc063
  norm := norm0970
  time := time0970
  geometry := ⟨(11/20),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0970_valid : cell0970.Valid where
  arc := arc063_valid
  norm := norm0970_valid
  time := time0970_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0971 : CellCertificate := {
  arc := arc069
  norm := norm0971
  time := time0971
  geometry := ⟨(13789/25000),(775127/1000000),(958063/1000000),(856817/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0971_valid : cell0971.Valid where
  arc := arc069_valid
  norm := norm0971_valid
  time := time0971_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0972 : CellCertificate := {
  arc := arc073
  norm := norm0972
  time := time0972
  geometry := ⟨(3457/6250),(775127/1000000),(958063/1000000),(856817/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0972_valid : cell0972.Valid where
  arc := arc073_valid
  norm := norm0972_valid
  time := time0972_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0973 : CellCertificate := {
  arc := arc075
  norm := norm0973
  time := time0973
  geometry := ⟨(89/160),(775127/1000000),(958063/1000000),(856817/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0973_valid : cell0973.Valid where
  arc := arc075_valid
  norm := norm0973_valid
  time := time0973_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0974 : CellCertificate := {
  arc := arc078
  norm := norm0974
  time := time0974
  geometry := ⟨(55937/100000),(775127/1000000),(958063/1000000),(856817/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0974_valid : cell0974.Valid where
  arc := arc078_valid
  norm := norm0974_valid
  time := time0974_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0975 : CellCertificate := {
  arc := arc080
  norm := norm0975
  time := time0975
  geometry := ⟨(9/16),(775127/1000000),(958063/1000000),(856817/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0975_valid : cell0975.Valid where
  arc := arc080_valid
  norm := norm0975_valid
  time := time0975_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0976 : CellCertificate := {
  arc := arc082
  norm := norm0976
  time := time0976
  geometry := ⟨(28281/50000),(775127/1000000),(958063/1000000),(856817/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0976_valid : cell0976.Valid where
  arc := arc082_valid
  norm := norm0976_valid
  time := time0976_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0977 : CellCertificate := {
  arc := arc084
  norm := norm0977
  time := time0977
  geometry := ⟨(91/160),(775127/1000000),(958063/1000000),(856817/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0977_valid : cell0977.Valid where
  arc := arc084_valid
  norm := norm0977_valid
  time := time0977_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0978 : CellCertificate := {
  arc := arc085
  norm := norm0978
  time := time0978
  geometry := ⟨(57187/100000),(775127/1000000),(958063/1000000),(856817/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0978_valid : cell0978.Valid where
  arc := arc085_valid
  norm := norm0978_valid
  time := time0978_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0979 : CellCertificate := {
  arc := arc086
  norm := norm0979
  time := time0979
  geometry := ⟨(23/40),(775127/1000000),(958063/1000000),(856817/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0979_valid : cell0979.Valid where
  arc := arc086_valid
  norm := norm0979_valid
  time := time0979_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

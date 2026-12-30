module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch203
import all Strichartz.RadialEndpoint30NormBatch203
public import Strichartz.RadialAssembly30TimeBatch203
import all Strichartz.RadialAssembly30TimeBatch203

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2030 : CellCertificate := {
  arc := arc049
  norm := norm2030
  time := time2030
  geometry := ⟨(87/160),(748213/1000000),(96487/100000),(54091/62500)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2030_valid : cell2030.Valid where
  arc := arc049_valid
  norm := norm2030_valid
  time := time2030_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2031 : CellCertificate := {
  arc := arc053
  norm := norm2031
  time := time2031
  geometry := ⟨(54687/100000),(748213/1000000),(96487/100000),(54091/62500)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2031_valid : cell2031.Valid where
  arc := arc053_valid
  norm := norm2031_valid
  time := time2031_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2032 : CellCertificate := {
  arc := arc059
  norm := norm2032
  time := time2032
  geometry := ⟨(11/20),(748213/1000000),(96487/100000),(54091/62500)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2032_valid : cell2032.Valid where
  arc := arc059_valid
  norm := norm2032_valid
  time := time2032_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2033 : CellCertificate := {
  arc := arc069
  norm := norm2033
  time := time2033
  geometry := ⟨(89/160),(386201/500000),(480743/500000),(172193/200000)⟩
  tangent := ⟨148942,39919,97211⟩
}
theorem cell2033_valid : cell2033.Valid where
  arc := arc069_valid
  norm := norm2033_valid
  time := time2033_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2034 : CellCertificate := {
  arc := arc078
  norm := norm2034
  time := time2034
  geometry := ⟨(9/16),(386201/500000),(480743/500000),(172193/200000)⟩
  tangent := ⟨148942,39919,97211⟩
}
theorem cell2034_valid : cell2034.Valid where
  arc := arc078_valid
  norm := norm2034_valid
  time := time2034_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2035 : CellCertificate := {
  arc := arc082
  norm := norm2035
  time := time2035
  geometry := ⟨(23/40),(386201/500000),(480743/500000),(172193/200000)⟩
  tangent := ⟨148942,39919,97211⟩
}
theorem cell2035_valid : cell2035.Valid where
  arc := arc082_valid
  norm := norm2035_valid
  time := time2035_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2036 : CellCertificate := {
  arc := arc087
  norm := norm2036
  time := time2036
  geometry := ⟨(47/80),(386201/500000),(480743/500000),(172193/200000)⟩
  tangent := ⟨148942,39919,97211⟩
}
theorem cell2036_valid : cell2036.Valid where
  arc := arc087_valid
  norm := norm2036_valid
  time := time2036_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2037 : CellCertificate := {
  arc := arc091
  norm := norm2037
  time := time2037
  geometry := ⟨(3/5),(386201/500000),(480743/500000),(172193/200000)⟩
  tangent := ⟨148942,39919,97211⟩
}
theorem cell2037_valid : cell2037.Valid where
  arc := arc091_valid
  norm := norm2037_valid
  time := time2037_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2038 : CellCertificate := {
  arc := arc095
  norm := norm2038
  time := time2038
  geometry := ⟨(31/50),(160703/200000),(191213/200000),(428789/500000)⟩
  tangent := ⟨148943,39920,97209⟩
}
theorem cell2038_valid : cell2038.Valid where
  arc := arc095_valid
  norm := norm2038_valid
  time := time2038_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2039 : CellCertificate := {
  arc := arc100
  norm := norm2039
  time := time2039
  geometry := ⟨(16/25),(160703/200000),(191213/200000),(428789/500000)⟩
  tangent := ⟨148943,39920,97209⟩
}
theorem cell2039_valid : cell2039.Valid where
  arc := arc100_valid
  norm := norm2039_valid
  time := time2039_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

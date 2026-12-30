module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch211
import all Strichartz.RadialEndpoint30NormBatch211
public import Strichartz.RadialAssembly30TimeBatch211
import all Strichartz.RadialAssembly30TimeBatch211

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2110 : CellCertificate := {
  arc := arc027
  norm := norm2110
  time := time2110
  geometry := ⟨(6289/12500),(148359/200000),(15131/15625),(428933/500000)⟩
  tangent := ⟨147790,39317,97717⟩
}
theorem cell2110_valid : cell2110.Valid where
  arc := arc027_valid
  norm := norm2110_valid
  time := time2110_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2111 : CellCertificate := {
  arc := arc029
  norm := norm2111
  time := time2111
  geometry := ⟨(81/160),(148359/200000),(15131/15625),(428933/500000)⟩
  tangent := ⟨147790,39317,97717⟩
}
theorem cell2111_valid : cell2111.Valid where
  arc := arc029_valid
  norm := norm2111_valid
  time := time2111_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2112 : CellCertificate := {
  arc := arc031
  norm := norm2112
  time := time2112
  geometry := ⟨(50937/100000),(148359/200000),(15131/15625),(428933/500000)⟩
  tangent := ⟨147790,39317,97717⟩
}
theorem cell2112_valid : cell2112.Valid where
  arc := arc031_valid
  norm := norm2112_valid
  time := time2112_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2113 : CellCertificate := {
  arc := arc033
  norm := norm2113
  time := time2113
  geometry := ⟨(41/80),(148359/200000),(15131/15625),(428933/500000)⟩
  tangent := ⟨147790,39317,97717⟩
}
theorem cell2113_valid : cell2113.Valid where
  arc := arc033_valid
  norm := norm2113_valid
  time := time2113_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2114 : CellCertificate := {
  arc := arc035
  norm := norm2114
  time := time2114
  geometry := ⟨(25781/50000),(148359/200000),(15131/15625),(428933/500000)⟩
  tangent := ⟨147790,39317,97717⟩
}
theorem cell2114_valid : cell2114.Valid where
  arc := arc035_valid
  norm := norm2114_valid
  time := time2114_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2115 : CellCertificate := {
  arc := arc036
  norm := norm2115
  time := time2115
  geometry := ⟨(83/160),(148359/200000),(15131/15625),(428933/500000)⟩
  tangent := ⟨147790,39317,97717⟩
}
theorem cell2115_valid : cell2115.Valid where
  arc := arc036_valid
  norm := norm2115_valid
  time := time2115_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2116 : CellCertificate := {
  arc := arc037
  norm := norm2116
  time := time2116
  geometry := ⟨(21/40),(148359/200000),(15131/15625),(428933/500000)⟩
  tangent := ⟨147790,39317,97717⟩
}
theorem cell2116_valid : cell2116.Valid where
  arc := arc037_valid
  norm := norm2116_valid
  time := time2116_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2117 : CellCertificate := {
  arc := arc039
  norm := norm2117
  time := time2117
  geometry := ⟨(17/32),(148359/200000),(15131/15625),(428933/500000)⟩
  tangent := ⟨147790,39317,97717⟩
}
theorem cell2117_valid : cell2117.Valid where
  arc := arc039_valid
  norm := norm2117_valid
  time := time2117_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2118 : CellCertificate := {
  arc := arc043
  norm := norm2118
  time := time2118
  geometry := ⟨(43/80),(148359/200000),(15131/15625),(428933/500000)⟩
  tangent := ⟨147790,39317,97717⟩
}
theorem cell2118_valid : cell2118.Valid where
  arc := arc043_valid
  norm := norm2118_valid
  time := time2118_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2119 : CellCertificate := {
  arc := arc047
  norm := norm2119
  time := time2119
  geometry := ⟨(87/160),(148359/200000),(15131/15625),(428933/500000)⟩
  tangent := ⟨147790,39317,97717⟩
}
theorem cell2119_valid : cell2119.Valid where
  arc := arc047_valid
  norm := norm2119_valid
  time := time2119_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

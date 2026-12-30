module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch106
import all Strichartz.RadialEndpoint30NormBatch106
public import Strichartz.RadialAssembly30TimeBatch106
import all Strichartz.RadialAssembly30TimeBatch106

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1060 : CellCertificate := {
  arc := arc026
  norm := norm1060
  time := time1060
  geometry := ⟨(1/2),(690233/1000000),(96077/100000),(873081/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1060_valid : cell1060.Valid where
  arc := arc026_valid
  norm := norm1060_valid
  time := time1060_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1061 : CellCertificate := {
  arc := arc027
  norm := norm1061
  time := time1061
  geometry := ⟨(12539/25000),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1061_valid : cell1061.Valid where
  arc := arc027_valid
  norm := norm1061_valid
  time := time1061_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1062 : CellCertificate := {
  arc := arc028
  norm := norm1062
  time := time1062
  geometry := ⟨(6289/12500),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1062_valid : cell1062.Valid where
  arc := arc028_valid
  norm := norm1062_valid
  time := time1062_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1063 : CellCertificate := {
  arc := arc029
  norm := norm1063
  time := time1063
  geometry := ⟨(12617/25000),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1063_valid : cell1063.Valid where
  arc := arc029_valid
  norm := norm1063_valid
  time := time1063_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1064 : CellCertificate := {
  arc := arc030
  norm := norm1064
  time := time1064
  geometry := ⟨(81/160),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1064_valid : cell1064.Valid where
  arc := arc030_valid
  norm := norm1064_valid
  time := time1064_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1065 : CellCertificate := {
  arc := arc031
  norm := norm1065
  time := time1065
  geometry := ⟨(50937/100000),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1065_valid : cell1065.Valid where
  arc := arc031_valid
  norm := norm1065_valid
  time := time1065_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1066 : CellCertificate := {
  arc := arc033
  norm := norm1066
  time := time1066
  geometry := ⟨(41/80),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1066_valid : cell1066.Valid where
  arc := arc033_valid
  norm := norm1066_valid
  time := time1066_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1067 : CellCertificate := {
  arc := arc035
  norm := norm1067
  time := time1067
  geometry := ⟨(25781/50000),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1067_valid : cell1067.Valid where
  arc := arc035_valid
  norm := norm1067_valid
  time := time1067_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1068 : CellCertificate := {
  arc := arc036
  norm := norm1068
  time := time1068
  geometry := ⟨(83/160),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1068_valid : cell1068.Valid where
  arc := arc036_valid
  norm := norm1068_valid
  time := time1068_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1069 : CellCertificate := {
  arc := arc037
  norm := norm1069
  time := time1069
  geometry := ⟨(52187/100000),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1069_valid : cell1069.Valid where
  arc := arc037_valid
  norm := norm1069_valid
  time := time1069_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

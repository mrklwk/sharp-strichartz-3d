module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch206
import all Strichartz.RadialEndpoint30NormBatch206
public import Strichartz.RadialAssembly30TimeBatch206
import all Strichartz.RadialAssembly30TimeBatch206

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2060 : CellCertificate := {
  arc := arc022
  norm := norm2060
  time := time2060
  geometry := ⟨(49/100),(716829/1000000),(968637/1000000),(867609/1000000)⟩
  tangent := ⟨147750,39296,97735⟩
}
theorem cell2060_valid : cell2060.Valid where
  arc := arc022_valid
  norm := norm2060_valid
  time := time2060_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2061 : CellCertificate := {
  arc := arc023
  norm := norm2061
  time := time2061
  geometry := ⟨(197/400),(716829/1000000),(968637/1000000),(867609/1000000)⟩
  tangent := ⟨147750,39296,97735⟩
}
theorem cell2061_valid : cell2061.Valid where
  arc := arc023_valid
  norm := norm2061_valid
  time := time2061_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2062 : CellCertificate := {
  arc := arc024
  norm := norm2062
  time := time2062
  geometry := ⟨(99/200),(716829/1000000),(968637/1000000),(867609/1000000)⟩
  tangent := ⟨147750,39296,97735⟩
}
theorem cell2062_valid : cell2062.Valid where
  arc := arc024_valid
  norm := norm2062_valid
  time := time2062_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2063 : CellCertificate := {
  arc := arc025
  norm := norm2063
  time := time2063
  geometry := ⟨(199/400),(716829/1000000),(968637/1000000),(867609/1000000)⟩
  tangent := ⟨147750,39296,97735⟩
}
theorem cell2063_valid : cell2063.Valid where
  arc := arc025_valid
  norm := norm2063_valid
  time := time2063_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2064 : CellCertificate := {
  arc := arc026
  norm := norm2064
  time := time2064
  geometry := ⟨(1/2),(716829/1000000),(968637/1000000),(867609/1000000)⟩
  tangent := ⟨147750,39296,97735⟩
}
theorem cell2064_valid : cell2064.Valid where
  arc := arc026_valid
  norm := norm2064_valid
  time := time2064_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2065 : CellCertificate := {
  arc := arc027
  norm := norm2065
  time := time2065
  geometry := ⟨(6289/12500),(744991/1000000),(48331/50000),(861717/1000000)⟩
  tangent := ⟨148319,39593,97484⟩
}
theorem cell2065_valid : cell2065.Valid where
  arc := arc027_valid
  norm := norm2065_valid
  time := time2065_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2066 : CellCertificate := {
  arc := arc029
  norm := norm2066
  time := time2066
  geometry := ⟨(81/160),(744991/1000000),(48331/50000),(861717/1000000)⟩
  tangent := ⟨148319,39593,97484⟩
}
theorem cell2066_valid : cell2066.Valid where
  arc := arc029_valid
  norm := norm2066_valid
  time := time2066_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2067 : CellCertificate := {
  arc := arc031
  norm := norm2067
  time := time2067
  geometry := ⟨(50937/100000),(744991/1000000),(48331/50000),(861717/1000000)⟩
  tangent := ⟨148319,39593,97484⟩
}
theorem cell2067_valid : cell2067.Valid where
  arc := arc031_valid
  norm := norm2067_valid
  time := time2067_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2068 : CellCertificate := {
  arc := arc033
  norm := norm2068
  time := time2068
  geometry := ⟨(41/80),(744991/1000000),(48331/50000),(861717/1000000)⟩
  tangent := ⟨148319,39593,97484⟩
}
theorem cell2068_valid : cell2068.Valid where
  arc := arc033_valid
  norm := norm2068_valid
  time := time2068_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2069 : CellCertificate := {
  arc := arc035
  norm := norm2069
  time := time2069
  geometry := ⟨(25781/50000),(744991/1000000),(48331/50000),(861717/1000000)⟩
  tangent := ⟨148319,39593,97484⟩
}
theorem cell2069_valid : cell2069.Valid where
  arc := arc035_valid
  norm := norm2069_valid
  time := time2069_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

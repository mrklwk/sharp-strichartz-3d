module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch197
import all Strichartz.RadialEndpoint30NormBatch197
public import Strichartz.RadialAssembly30TimeBatch197
import all Strichartz.RadialAssembly30TimeBatch197

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1970 : CellCertificate := {
  arc := arc018
  norm := norm1970
  time := time1970
  geometry := ⟨(47/100),(361453/500000),(192979/200000),(27349/31250)⟩
  tangent := ⟨148334,39601,97477⟩
}
theorem cell1970_valid : cell1970.Valid where
  arc := arc018_valid
  norm := norm1970_valid
  time := time1970_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1971 : CellCertificate := {
  arc := arc019
  norm := norm1971
  time := time1971
  geometry := ⟨(19/40),(361453/500000),(192979/200000),(27349/31250)⟩
  tangent := ⟨148334,39601,97477⟩
}
theorem cell1971_valid : cell1971.Valid where
  arc := arc019_valid
  norm := norm1971_valid
  time := time1971_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1972 : CellCertificate := {
  arc := arc020
  norm := norm1972
  time := time1972
  geometry := ⟨(12/25),(361453/500000),(192979/200000),(27349/31250)⟩
  tangent := ⟨148334,39601,97477⟩
}
theorem cell1972_valid : cell1972.Valid where
  arc := arc020_valid
  norm := norm1972_valid
  time := time1972_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1973 : CellCertificate := {
  arc := arc021
  norm := norm1973
  time := time1973
  geometry := ⟨(97/200),(361453/500000),(192979/200000),(27349/31250)⟩
  tangent := ⟨148334,39601,97477⟩
}
theorem cell1973_valid : cell1973.Valid where
  arc := arc021_valid
  norm := norm1973_valid
  time := time1973_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1974 : CellCertificate := {
  arc := arc022
  norm := norm1974
  time := time1974
  geometry := ⟨(49/100),(361453/500000),(192979/200000),(27349/31250)⟩
  tangent := ⟨148334,39601,97477⟩
}
theorem cell1974_valid : cell1974.Valid where
  arc := arc022_valid
  norm := norm1974_valid
  time := time1974_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1975 : CellCertificate := {
  arc := arc023
  norm := norm1975
  time := time1975
  geometry := ⟨(99/200),(361453/500000),(192979/200000),(27349/31250)⟩
  tangent := ⟨148334,39601,97477⟩
}
theorem cell1975_valid : cell1975.Valid where
  arc := arc023_valid
  norm := norm1975_valid
  time := time1975_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1976 : CellCertificate := {
  arc := arc025
  norm := norm1976
  time := time1976
  geometry := ⟨(199/400),(361453/500000),(192979/200000),(27349/31250)⟩
  tangent := ⟨148334,39601,97477⟩
}
theorem cell1976_valid : cell1976.Valid where
  arc := arc025_valid
  norm := norm1976_valid
  time := time1976_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1977 : CellCertificate := {
  arc := arc026
  norm := norm1977
  time := time1977
  geometry := ⟨(1/2),(361453/500000),(192979/200000),(27349/31250)⟩
  tangent := ⟨148334,39601,97477⟩
}
theorem cell1977_valid : cell1977.Valid where
  arc := arc026_valid
  norm := norm1977_valid
  time := time1977_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1978 : CellCertificate := {
  arc := arc027
  norm := norm1978
  time := time1978
  geometry := ⟨(6289/12500),(751743/1000000),(481539/500000),(869189/1000000)⟩
  tangent := ⟨148908,39902,97224⟩
}
theorem cell1978_valid : cell1978.Valid where
  arc := arc027_valid
  norm := norm1978_valid
  time := time1978_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1979 : CellCertificate := {
  arc := arc029
  norm := norm1979
  time := time1979
  geometry := ⟨(81/160),(751743/1000000),(481539/500000),(869189/1000000)⟩
  tangent := ⟨148908,39902,97224⟩
}
theorem cell1979_valid : cell1979.Valid where
  arc := arc029_valid
  norm := norm1979_valid
  time := time1979_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch210
import all Strichartz.RadialEndpoint30NormBatch210
public import Strichartz.RadialAssembly30TimeBatch210
import all Strichartz.RadialAssembly30TimeBatch210

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2100 : CellCertificate := {
  arc := arc017
  norm := norm2100
  time := time2100
  geometry := ⟨(93/200),(356871/500000),(970491/1000000),(215947/250000)⟩
  tangent := ⟨147171,38994,97992⟩
}
theorem cell2100_valid : cell2100.Valid where
  arc := arc017_valid
  norm := norm2100_valid
  time := time2100_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2101 : CellCertificate := {
  arc := arc018
  norm := norm2101
  time := time2101
  geometry := ⟨(47/100),(356871/500000),(970491/1000000),(215947/250000)⟩
  tangent := ⟨147171,38994,97992⟩
}
theorem cell2101_valid : cell2101.Valid where
  arc := arc018_valid
  norm := norm2101_valid
  time := time2101_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2102 : CellCertificate := {
  arc := arc019
  norm := norm2102
  time := time2102
  geometry := ⟨(19/40),(356871/500000),(970491/1000000),(215947/250000)⟩
  tangent := ⟨147171,38994,97992⟩
}
theorem cell2102_valid : cell2102.Valid where
  arc := arc019_valid
  norm := norm2102_valid
  time := time2102_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2103 : CellCertificate := {
  arc := arc020
  norm := norm2103
  time := time2103
  geometry := ⟨(12/25),(356871/500000),(970491/1000000),(215947/250000)⟩
  tangent := ⟨147171,38994,97992⟩
}
theorem cell2103_valid : cell2103.Valid where
  arc := arc020_valid
  norm := norm2103_valid
  time := time2103_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2104 : CellCertificate := {
  arc := arc021
  norm := norm2104
  time := time2104
  geometry := ⟨(97/200),(356871/500000),(970491/1000000),(215947/250000)⟩
  tangent := ⟨147171,38994,97992⟩
}
theorem cell2104_valid : cell2104.Valid where
  arc := arc021_valid
  norm := norm2104_valid
  time := time2104_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2105 : CellCertificate := {
  arc := arc022
  norm := norm2105
  time := time2105
  geometry := ⟨(49/100),(356871/500000),(970491/1000000),(215947/250000)⟩
  tangent := ⟨147171,38994,97992⟩
}
theorem cell2105_valid : cell2105.Valid where
  arc := arc022_valid
  norm := norm2105_valid
  time := time2105_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2106 : CellCertificate := {
  arc := arc023
  norm := norm2106
  time := time2106
  geometry := ⟨(197/400),(356871/500000),(970491/1000000),(215947/250000)⟩
  tangent := ⟨147171,38994,97992⟩
}
theorem cell2106_valid : cell2106.Valid where
  arc := arc023_valid
  norm := norm2106_valid
  time := time2106_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2107 : CellCertificate := {
  arc := arc024
  norm := norm2107
  time := time2107
  geometry := ⟨(99/200),(356871/500000),(970491/1000000),(215947/250000)⟩
  tangent := ⟨147171,38994,97992⟩
}
theorem cell2107_valid : cell2107.Valid where
  arc := arc024_valid
  norm := norm2107_valid
  time := time2107_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2108 : CellCertificate := {
  arc := arc025
  norm := norm2108
  time := time2108
  geometry := ⟨(199/400),(356871/500000),(970491/1000000),(215947/250000)⟩
  tangent := ⟨147171,38994,97992⟩
}
theorem cell2108_valid : cell2108.Valid where
  arc := arc025_valid
  norm := norm2108_valid
  time := time2108_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2109 : CellCertificate := {
  arc := arc026
  norm := norm2109
  time := time2109
  geometry := ⟨(1/2),(356871/500000),(970491/1000000),(215947/250000)⟩
  tangent := ⟨147171,38994,97992⟩
}
theorem cell2109_valid : cell2109.Valid where
  arc := arc026_valid
  norm := norm2109_valid
  time := time2109_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

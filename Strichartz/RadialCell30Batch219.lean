module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch219
import all Strichartz.RadialEndpoint30NormBatch219
public import Strichartz.RadialAssembly30TimeBatch219
import all Strichartz.RadialAssembly30TimeBatch219

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2190 : CellCertificate := {
  arc := arc021
  norm := norm2190
  time := time2190
  geometry := ⟨(97/200),(353981/500000),(48703/50000),(855871/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2190_valid : cell2190.Valid where
  arc := arc021_valid
  norm := norm2190_valid
  time := time2190_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2191 : CellCertificate := {
  arc := arc022
  norm := norm2191
  time := time2191
  geometry := ⟨(49/100),(353981/500000),(48703/50000),(855871/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2191_valid : cell2191.Valid where
  arc := arc022_valid
  norm := norm2191_valid
  time := time2191_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2192 : CellCertificate := {
  arc := arc023
  norm := norm2192
  time := time2192
  geometry := ⟨(197/400),(353981/500000),(48703/50000),(855871/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2192_valid : cell2192.Valid where
  arc := arc023_valid
  norm := norm2192_valid
  time := time2192_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2193 : CellCertificate := {
  arc := arc024
  norm := norm2193
  time := time2193
  geometry := ⟨(99/200),(353981/500000),(48703/50000),(855871/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2193_valid : cell2193.Valid where
  arc := arc024_valid
  norm := norm2193_valid
  time := time2193_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2194 : CellCertificate := {
  arc := arc025
  norm := norm2194
  time := time2194
  geometry := ⟨(199/400),(353981/500000),(48703/50000),(855871/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2194_valid : cell2194.Valid where
  arc := arc025_valid
  norm := norm2194_valid
  time := time2194_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2195 : CellCertificate := {
  arc := arc026
  norm := norm2195
  time := time2195
  geometry := ⟨(1/2),(353981/500000),(48703/50000),(855871/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2195_valid : cell2195.Valid where
  arc := arc026_valid
  norm := norm2195_valid
  time := time2195_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2196 : CellCertificate := {
  arc := arc027
  norm := norm2196
  time := time2196
  geometry := ⟨(6289/12500),(367763/500000),(97179/100000),(21247/25000)⟩
  tangent := ⟨147186,39001,97986⟩
}
theorem cell2196_valid : cell2196.Valid where
  arc := arc027_valid
  norm := norm2196_valid
  time := time2196_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2197 : CellCertificate := {
  arc := arc029
  norm := norm2197
  time := time2197
  geometry := ⟨(81/160),(367763/500000),(97179/100000),(21247/25000)⟩
  tangent := ⟨147186,39001,97986⟩
}
theorem cell2197_valid : cell2197.Valid where
  arc := arc029_valid
  norm := norm2197_valid
  time := time2197_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2198 : CellCertificate := {
  arc := arc031
  norm := norm2198
  time := time2198
  geometry := ⟨(50937/100000),(367763/500000),(97179/100000),(21247/25000)⟩
  tangent := ⟨147186,39001,97986⟩
}
theorem cell2198_valid : cell2198.Valid where
  arc := arc031_valid
  norm := norm2198_valid
  time := time2198_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2199 : CellCertificate := {
  arc := arc033
  norm := norm2199
  time := time2199
  geometry := ⟨(41/80),(367763/500000),(97179/100000),(21247/25000)⟩
  tangent := ⟨147186,39001,97986⟩
}
theorem cell2199_valid : cell2199.Valid where
  arc := arc033_valid
  norm := norm2199_valid
  time := time2199_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

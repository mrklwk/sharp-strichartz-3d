module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch124
import all Strichartz.RadialEndpoint30NormBatch124
public import Strichartz.RadialAssembly30TimeBatch124
import all Strichartz.RadialAssembly30TimeBatch124

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1240 : CellCertificate := {
  arc := arc093
  norm := norm1240
  time := time1240
  geometry := ⟨(59687/100000),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1240_valid : cell1240.Valid where
  arc := arc093_valid
  norm := norm1240_valid
  time := time1240_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1241 : CellCertificate := {
  arc := arc094
  norm := norm1241
  time := time1241
  geometry := ⟨(3/5),(155857/200000),(239521/250000),(107669/125000)⟩
  tangent := ⟨144856,37791,99037⟩
}
theorem cell1241_valid : cell1241.Valid where
  arc := arc094_valid
  norm := norm1241_valid
  time := time1241_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1242 : CellCertificate := {
  arc := arc095
  norm := norm1242
  time := time1242
  geometry := ⟨(121/200),(809773/1000000),(59581/62500),(214303/250000)⟩
  tangent := ⟨144875,37801,99028⟩
}
theorem cell1242_valid : cell1242.Valid where
  arc := arc095_valid
  norm := norm1242_valid
  time := time1242_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1243 : CellCertificate := {
  arc := arc097
  norm := norm1243
  time := time1243
  geometry := ⟨(61/100),(809773/1000000),(59581/62500),(214303/250000)⟩
  tangent := ⟨144875,37801,99028⟩
}
theorem cell1243_valid : cell1243.Valid where
  arc := arc097_valid
  norm := norm1243_valid
  time := time1243_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1244 : CellCertificate := {
  arc := arc098
  norm := norm1244
  time := time1244
  geometry := ⟨(31/50),(809773/1000000),(59581/62500),(214303/250000)⟩
  tangent := ⟨144875,37801,99028⟩
}
theorem cell1244_valid : cell1244.Valid where
  arc := arc098_valid
  norm := norm1244_valid
  time := time1244_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1245 : CellCertificate := {
  arc := arc100
  norm := norm1245
  time := time1245
  geometry := ⟨(63/100),(809773/1000000),(59581/62500),(214303/250000)⟩
  tangent := ⟨144875,37801,99028⟩
}
theorem cell1245_valid : cell1245.Valid where
  arc := arc100_valid
  norm := norm1245_valid
  time := time1245_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1246 : CellCertificate := {
  arc := arc101
  norm := norm1246
  time := time1246
  geometry := ⟨(16/25),(809773/1000000),(59581/62500),(214303/250000)⟩
  tangent := ⟨144875,37801,99028⟩
}
theorem cell1246_valid : cell1246.Valid where
  arc := arc101_valid
  norm := norm1246_valid
  time := time1246_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1247 : CellCertificate := {
  arc := arc102
  norm := norm1247
  time := time1247
  geometry := ⟨(33/50),(809773/1000000),(59581/62500),(214303/250000)⟩
  tangent := ⟨144875,37801,99028⟩
}
theorem cell1247_valid : cell1247.Valid where
  arc := arc102_valid
  norm := norm1247_valid
  time := time1247_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1248 : CellCertificate := {
  arc := arc104
  norm := norm1248
  time := time1248
  geometry := ⟨(17/25),(809773/1000000),(59581/62500),(214303/250000)⟩
  tangent := ⟨144875,37801,99028⟩
}
theorem cell1248_valid : cell1248.Valid where
  arc := arc104_valid
  norm := norm1248_valid
  time := time1248_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1249 : CellCertificate := {
  arc := arc105
  norm := norm1249
  time := time1249
  geometry := ⟨(37/50),(854461/1000000),(944239/1000000),(855711/1000000)⟩
  tangent := ⟨144868,37797,99031⟩
}
theorem cell1249_valid : cell1249.Valid where
  arc := arc105_valid
  norm := norm1249_valid
  time := time1249_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

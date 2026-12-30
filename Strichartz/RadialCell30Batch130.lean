module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch130
import all Strichartz.RadialEndpoint30NormBatch130
public import Strichartz.RadialAssembly30TimeBatch130
import all Strichartz.RadialAssembly30TimeBatch130

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1300 : CellCertificate := {
  arc := arc014
  norm := norm1300
  time := time1300
  geometry := ⟨(23/50),(614019/1000000),(48029/50000),(869691/1000000)⟩
  tangent := ⟨123607,27236,109962⟩
}
theorem cell1300_valid : cell1300.Valid where
  arc := arc014_valid
  norm := norm1300_valid
  time := time1300_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1301 : CellCertificate := {
  arc := arc017
  norm := norm1301
  time := time1301
  geometry := ⟨(47/100),(142181/200000),(239319/250000),(10911/12500)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1301_valid : cell1301.Valid where
  arc := arc017_valid
  norm := norm1301_valid
  time := time1301_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1302 : CellCertificate := {
  arc := arc019
  norm := norm1302
  time := time1302
  geometry := ⟨(12/25),(142181/200000),(239319/250000),(10911/12500)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1302_valid : cell1302.Valid where
  arc := arc019_valid
  norm := norm1302_valid
  time := time1302_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1303 : CellCertificate := {
  arc := arc021
  norm := norm1303
  time := time1303
  geometry := ⟨(97/200),(142181/200000),(239319/250000),(10911/12500)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1303_valid : cell1303.Valid where
  arc := arc021_valid
  norm := norm1303_valid
  time := time1303_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1304 : CellCertificate := {
  arc := arc022
  norm := norm1304
  time := time1304
  geometry := ⟨(49/100),(142181/200000),(239319/250000),(10911/12500)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1304_valid : cell1304.Valid where
  arc := arc022_valid
  norm := norm1304_valid
  time := time1304_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1305 : CellCertificate := {
  arc := arc023
  norm := norm1305
  time := time1305
  geometry := ⟨(99/200),(142181/200000),(239319/250000),(10911/12500)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1305_valid : cell1305.Valid where
  arc := arc023_valid
  norm := norm1305_valid
  time := time1305_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1306 : CellCertificate := {
  arc := arc025
  norm := norm1306
  time := time1306
  geometry := ⟨(1/2),(142181/200000),(239319/250000),(10911/12500)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1306_valid : cell1306.Valid where
  arc := arc025_valid
  norm := norm1306_valid
  time := time1306_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1307 : CellCertificate := {
  arc := arc027
  norm := norm1307
  time := time1307
  geometry := ⟨(81/160),(187807/250000),(477493/500000),(8689/10000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1307_valid : cell1307.Valid where
  arc := arc027_valid
  norm := norm1307_valid
  time := time1307_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1308 : CellCertificate := {
  arc := arc031
  norm := norm1308
  time := time1308
  geometry := ⟨(41/80),(187807/250000),(477493/500000),(8689/10000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1308_valid : cell1308.Valid where
  arc := arc031_valid
  norm := norm1308_valid
  time := time1308_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1309 : CellCertificate := {
  arc := arc035
  norm := norm1309
  time := time1309
  geometry := ⟨(83/160),(187807/250000),(477493/500000),(8689/10000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1309_valid : cell1309.Valid where
  arc := arc035_valid
  norm := norm1309_valid
  time := time1309_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch129
import all Strichartz.RadialEndpoint30NormBatch129
public import Strichartz.RadialAssembly30TimeBatch129
import all Strichartz.RadialAssembly30TimeBatch129

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1290 : CellCertificate := {
  arc := arc104
  norm := norm1290
  time := time1290
  geometry := ⟨(17/25),(802313/1000000),(473481/500000),(4293/5000)⟩
  tangent := ⟨127805,29240,107590⟩
}
theorem cell1290_valid : cell1290.Valid where
  arc := arc104_valid
  norm := norm1290_valid
  time := time1290_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1291 : CellCertificate := {
  arc := arc105
  norm := norm1291
  time := time1291
  geometry := ⟨(37/50),(845997/1000000),(11713/12500),(857101/1000000)⟩
  tangent := ⟨127794,29234,107598⟩
}
theorem cell1291_valid : cell1291.Valid where
  arc := arc105_valid
  norm := norm1291_valid
  time := time1291_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1292 : CellCertificate := {
  arc := arc106
  norm := norm1292
  time := time1292
  geometry := ⟨(4/5),(845997/1000000),(11713/12500),(857101/1000000)⟩
  tangent := ⟨127794,29234,107598⟩
}
theorem cell1292_valid : cell1292.Valid where
  arc := arc106_valid
  norm := norm1292_valid
  time := time1292_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1293 : CellCertificate := {
  arc := arc107
  norm := norm1293
  time := time1293
  geometry := ⟨1,(69/100),(231649/250000),(424941/500000)⟩
  tangent := ⟨123496,27184,110025⟩
}
theorem cell1293_valid : cell1293.Valid where
  arc := arc107_valid
  norm := norm1293_valid
  time := time1293_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1294 : CellCertificate := {
  arc := arc000
  norm := norm1294
  time := time1294
  geometry := ⟨(41/200),(272463/500000),(962403/1000000),(172501/200000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell1294_valid : cell1294.Valid where
  arc := arc000_valid
  norm := norm1294_valid
  time := time1294_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1295 : CellCertificate := {
  arc := arc004
  norm := norm1295
  time := time1295
  geometry := ⟨(123/400),(272463/500000),(962403/1000000),(172501/200000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell1295_valid : cell1295.Valid where
  arc := arc004_valid
  norm := norm1295_valid
  time := time1295_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1296 : CellCertificate := {
  arc := arc005
  norm := norm1296
  time := time1296
  geometry := ⟨(287/800),(272463/500000),(962403/1000000),(172501/200000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell1296_valid : cell1296.Valid where
  arc := arc005_valid
  norm := norm1296_valid
  time := time1296_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1297 : CellCertificate := {
  arc := arc006
  norm := norm1297
  time := time1297
  geometry := ⟨(41/100),(272463/500000),(962403/1000000),(172501/200000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell1297_valid : cell1297.Valid where
  arc := arc006_valid
  norm := norm1297_valid
  time := time1297_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1298 : CellCertificate := {
  arc := arc009
  norm := norm1298
  time := time1298
  geometry := ⟨(87/200),(614019/1000000),(48029/50000),(869691/1000000)⟩
  tangent := ⟨123607,27236,109962⟩
}
theorem cell1298_valid : cell1298.Valid where
  arc := arc009_valid
  norm := norm1298_valid
  time := time1298_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1299 : CellCertificate := {
  arc := arc012
  norm := norm1299
  time := time1299
  geometry := ⟨(179/400),(614019/1000000),(48029/50000),(869691/1000000)⟩
  tangent := ⟨123607,27236,109962⟩
}
theorem cell1299_valid : cell1299.Valid where
  arc := arc012_valid
  norm := norm1299_valid
  time := time1299_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

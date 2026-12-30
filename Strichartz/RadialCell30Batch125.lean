module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch125
import all Strichartz.RadialEndpoint30NormBatch125
public import Strichartz.RadialAssembly30TimeBatch125
import all Strichartz.RadialAssembly30TimeBatch125

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1250 : CellCertificate := {
  arc := arc106
  norm := norm1250
  time := time1250
  geometry := ⟨(4/5),(854461/1000000),(944239/1000000),(855711/1000000)⟩
  tangent := ⟨144868,37797,99031⟩
}
theorem cell1250_valid : cell1250.Valid where
  arc := arc106_valid
  norm := norm1250_valid
  time := time1250_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1251 : CellCertificate := {
  arc := arc107
  norm := norm1251
  time := time1251
  geometry := ⟨1,(69/100),(465469/500000),(13412/15625)⟩
  tangent := ⟨143248,36961,99777⟩
}
theorem cell1251_valid : cell1251.Valid where
  arc := arc107_valid
  norm := norm1251_valid
  time := time1251_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1252 : CellCertificate := {
  arc := arc000
  norm := norm1252
  time := time1252
  geometry := ⟨(41/200),(8486/15625),(962479/1000000),(430509/500000)⟩
  tangent := ⟨116723,24052,114126⟩
}
theorem cell1252_valid : cell1252.Valid where
  arc := arc000_valid
  norm := norm1252_valid
  time := time1252_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1253 : CellCertificate := {
  arc := arc004
  norm := norm1253
  time := time1253
  geometry := ⟨(123/400),(8486/15625),(962479/1000000),(430509/500000)⟩
  tangent := ⟨116723,24052,114126⟩
}
theorem cell1253_valid : cell1253.Valid where
  arc := arc004_valid
  norm := norm1253_valid
  time := time1253_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1254 : CellCertificate := {
  arc := arc005
  norm := norm1254
  time := time1254
  geometry := ⟨(287/800),(8486/15625),(962479/1000000),(430509/500000)⟩
  tangent := ⟨116723,24052,114126⟩
}
theorem cell1254_valid : cell1254.Valid where
  arc := arc005_valid
  norm := norm1254_valid
  time := time1254_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1255 : CellCertificate := {
  arc := arc006
  norm := norm1255
  time := time1255
  geometry := ⟨(41/100),(8486/15625),(962479/1000000),(430509/500000)⟩
  tangent := ⟨116723,24052,114126⟩
}
theorem cell1255_valid : cell1255.Valid where
  arc := arc006_valid
  norm := norm1255_valid
  time := time1255_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1256 : CellCertificate := {
  arc := arc009
  norm := norm1256
  time := time1256
  geometry := ⟨(87/200),(9549/15625),(24009/25000),(869199/1000000)⟩
  tangent := ⟨122163,26556,110808⟩
}
theorem cell1256_valid : cell1256.Valid where
  arc := arc009_valid
  norm := norm1256_valid
  time := time1256_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1257 : CellCertificate := {
  arc := arc012
  norm := norm1257
  time := time1257
  geometry := ⟨(179/400),(9549/15625),(24009/25000),(869199/1000000)⟩
  tangent := ⟨122163,26556,110808⟩
}
theorem cell1257_valid : cell1257.Valid where
  arc := arc012_valid
  norm := norm1257_valid
  time := time1257_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1258 : CellCertificate := {
  arc := arc014
  norm := norm1258
  time := time1258
  geometry := ⟨(23/50),(9549/15625),(24009/25000),(869199/1000000)⟩
  tangent := ⟨122163,26556,110808⟩
}
theorem cell1258_valid : cell1258.Valid where
  arc := arc014_valid
  norm := norm1258_valid
  time := time1258_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1259 : CellCertificate := {
  arc := arc017
  norm := norm1259
  time := time1259
  geometry := ⟨(47/100),(709219/1000000),(957357/1000000),(87179/100000)⟩
  tangent := ⟨127788,29231,107601⟩
}
theorem cell1259_valid : cell1259.Valid where
  arc := arc017_valid
  norm := norm1259_valid
  time := time1259_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

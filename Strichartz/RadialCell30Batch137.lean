module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch137
import all Strichartz.RadialEndpoint30NormBatch137
public import Strichartz.RadialAssembly30TimeBatch137
import all Strichartz.RadialAssembly30TimeBatch137

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1370 : CellCertificate := {
  arc := arc000
  norm := norm1370
  time := time1370
  geometry := ⟨(41/200),(274301/500000),(962753/1000000),(864273/1000000)⟩
  tangent := ⟨120336,25706,111897⟩
}
theorem cell1370_valid : cell1370.Valid where
  arc := arc000_valid
  norm := norm1370_valid
  time := time1370_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1371 : CellCertificate := {
  arc := arc004
  norm := norm1371
  time := time1371
  geometry := ⟨(123/400),(274301/500000),(962753/1000000),(864273/1000000)⟩
  tangent := ⟨120336,25706,111897⟩
}
theorem cell1371_valid : cell1371.Valid where
  arc := arc004_valid
  norm := norm1371_valid
  time := time1371_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1372 : CellCertificate := {
  arc := arc005
  norm := norm1372
  time := time1372
  geometry := ⟨(287/800),(274301/500000),(962753/1000000),(864273/1000000)⟩
  tangent := ⟨120336,25706,111897⟩
}
theorem cell1372_valid : cell1372.Valid where
  arc := arc005_valid
  norm := norm1372_valid
  time := time1372_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1373 : CellCertificate := {
  arc := arc006
  norm := norm1373
  time := time1373
  geometry := ⟨(41/100),(274301/500000),(962753/1000000),(864273/1000000)⟩
  tangent := ⟨120336,25706,111897⟩
}
theorem cell1373_valid : cell1373.Valid where
  arc := arc006_valid
  norm := norm1373_valid
  time := time1373_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1374 : CellCertificate := {
  arc := arc009
  norm := norm1374
  time := time1374
  geometry := ⟨(87/200),(123887/200000),(96089/100000),(870991/1000000)⟩
  tangent := ⟨125895,28322,108656⟩
}
theorem cell1374_valid : cell1374.Valid where
  arc := arc009_valid
  norm := norm1374_valid
  time := time1374_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1375 : CellCertificate := {
  arc := arc012
  norm := norm1375
  time := time1375
  geometry := ⟨(179/400),(123887/200000),(96089/100000),(870991/1000000)⟩
  tangent := ⟨125895,28322,108656⟩
}
theorem cell1375_valid : cell1375.Valid where
  arc := arc012_valid
  norm := norm1375_valid
  time := time1375_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1376 : CellCertificate := {
  arc := arc014
  norm := norm1376
  time := time1376
  geometry := ⟨(23/50),(123887/200000),(96089/100000),(870991/1000000)⟩
  tangent := ⟨125895,28322,108656⟩
}
theorem cell1376_valid : cell1376.Valid where
  arc := arc014_valid
  norm := norm1376_valid
  time := time1376_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1377 : CellCertificate := {
  arc := arc017
  norm := norm1377
  time := time1377
  geometry := ⟨(47/100),(178393/250000),(478867/500000),(436857/500000)⟩
  tangent := ⟨131664,31121,105510⟩
}
theorem cell1377_valid : cell1377.Valid where
  arc := arc017_valid
  norm := norm1377_valid
  time := time1377_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1378 : CellCertificate := {
  arc := arc019
  norm := norm1378
  time := time1378
  geometry := ⟨(12/25),(178393/250000),(478867/500000),(436857/500000)⟩
  tangent := ⟨131664,31121,105510⟩
}
theorem cell1378_valid : cell1378.Valid where
  arc := arc019_valid
  norm := norm1378_valid
  time := time1378_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1379 : CellCertificate := {
  arc := arc021
  norm := norm1379
  time := time1379
  geometry := ⟨(49/100),(178393/250000),(478867/500000),(436857/500000)⟩
  tangent := ⟨131664,31121,105510⟩
}
theorem cell1379_valid : cell1379.Valid where
  arc := arc021_valid
  norm := norm1379_valid
  time := time1379_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

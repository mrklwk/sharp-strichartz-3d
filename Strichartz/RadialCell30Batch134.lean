module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch134
import all Strichartz.RadialEndpoint30NormBatch134
public import Strichartz.RadialAssembly30TimeBatch134
import all Strichartz.RadialAssembly30TimeBatch134

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1340 : CellCertificate := {
  arc := arc017
  norm := norm1340
  time := time1340
  geometry := ⟨(47/100),(35611/50000),(957511/1000000),(873289/1000000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1340_valid : cell1340.Valid where
  arc := arc017_valid
  norm := norm1340_valid
  time := time1340_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1341 : CellCertificate := {
  arc := arc019
  norm := norm1341
  time := time1341
  geometry := ⟨(12/25),(35611/50000),(957511/1000000),(873289/1000000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1341_valid : cell1341.Valid where
  arc := arc019_valid
  norm := norm1341_valid
  time := time1341_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1342 : CellCertificate := {
  arc := arc021
  norm := norm1342
  time := time1342
  geometry := ⟨(97/200),(35611/50000),(957511/1000000),(873289/1000000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1342_valid : cell1342.Valid where
  arc := arc021_valid
  norm := norm1342_valid
  time := time1342_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1343 : CellCertificate := {
  arc := arc022
  norm := norm1343
  time := time1343
  geometry := ⟨(49/100),(35611/50000),(957511/1000000),(873289/1000000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1343_valid : cell1343.Valid where
  arc := arc022_valid
  norm := norm1343_valid
  time := time1343_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1344 : CellCertificate := {
  arc := arc023
  norm := norm1344
  time := time1344
  geometry := ⟨(99/200),(35611/50000),(957511/1000000),(873289/1000000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1344_valid : cell1344.Valid where
  arc := arc023_valid
  norm := norm1344_valid
  time := time1344_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1345 : CellCertificate := {
  arc := arc025
  norm := norm1345
  time := time1345
  geometry := ⟨(1/2),(35611/50000),(957511/1000000),(873289/1000000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell1345_valid : cell1345.Valid where
  arc := arc025_valid
  norm := norm1345_valid
  time := time1345_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1346 : CellCertificate := {
  arc := arc027
  norm := norm1346
  time := time1346
  geometry := ⟨(81/160),(376293/500000),(954913/1000000),(174021/200000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1346_valid : cell1346.Valid where
  arc := arc027_valid
  norm := norm1346_valid
  time := time1346_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1347 : CellCertificate := {
  arc := arc031
  norm := norm1347
  time := time1347
  geometry := ⟨(41/80),(376293/500000),(954913/1000000),(174021/200000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1347_valid : cell1347.Valid where
  arc := arc031_valid
  norm := norm1347_valid
  time := time1347_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1348 : CellCertificate := {
  arc := arc035
  norm := norm1348
  time := time1348
  geometry := ⟨(83/160),(376293/500000),(954913/1000000),(174021/200000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1348_valid : cell1348.Valid where
  arc := arc035_valid
  norm := norm1348_valid
  time := time1348_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1349 : CellCertificate := {
  arc := arc037
  norm := norm1349
  time := time1349
  geometry := ⟨(21/40),(376293/500000),(954913/1000000),(174021/200000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1349_valid : cell1349.Valid where
  arc := arc037_valid
  norm := norm1349_valid
  time := time1349_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

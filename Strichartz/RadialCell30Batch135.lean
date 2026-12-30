module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch135
import all Strichartz.RadialEndpoint30NormBatch135
public import Strichartz.RadialAssembly30TimeBatch135
import all Strichartz.RadialAssembly30TimeBatch135

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1350 : CellCertificate := {
  arc := arc039
  norm := norm1350
  time := time1350
  geometry := ⟨(17/32),(376293/500000),(954913/1000000),(174021/200000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1350_valid : cell1350.Valid where
  arc := arc039_valid
  norm := norm1350_valid
  time := time1350_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1351 : CellCertificate := {
  arc := arc043
  norm := norm1351
  time := time1351
  geometry := ⟨(43/80),(376293/500000),(954913/1000000),(174021/200000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1351_valid : cell1351.Valid where
  arc := arc043_valid
  norm := norm1351_valid
  time := time1351_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1352 : CellCertificate := {
  arc := arc047
  norm := norm1352
  time := time1352
  geometry := ⟨(87/160),(376293/500000),(954913/1000000),(174021/200000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1352_valid : cell1352.Valid where
  arc := arc047_valid
  norm := norm1352_valid
  time := time1352_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1353 : CellCertificate := {
  arc := arc053
  norm := norm1353
  time := time1353
  geometry := ⟨(54687/100000),(376293/500000),(954913/1000000),(174021/200000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1353_valid : cell1353.Valid where
  arc := arc053_valid
  norm := norm1353_valid
  time := time1353_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1354 : CellCertificate := {
  arc := arc059
  norm := norm1354
  time := time1354
  geometry := ⟨(11/20),(376293/500000),(954913/1000000),(174021/200000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1354_valid : cell1354.Valid where
  arc := arc059_valid
  norm := norm1354_valid
  time := time1354_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1355 : CellCertificate := {
  arc := arc069
  norm := norm1355
  time := time1355
  geometry := ⟨(89/160),(776901/1000000),(951931/1000000),(864949/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1355_valid : cell1355.Valid where
  arc := arc069_valid
  norm := norm1355_valid
  time := time1355_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1356 : CellCertificate := {
  arc := arc078
  norm := norm1356
  time := time1356
  geometry := ⟨(9/16),(776901/1000000),(951931/1000000),(864949/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1356_valid : cell1356.Valid where
  arc := arc078_valid
  norm := norm1356_valid
  time := time1356_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1357 : CellCertificate := {
  arc := arc082
  norm := norm1357
  time := time1357
  geometry := ⟨(91/160),(776901/1000000),(951931/1000000),(864949/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1357_valid : cell1357.Valid where
  arc := arc082_valid
  norm := norm1357_valid
  time := time1357_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1358 : CellCertificate := {
  arc := arc085
  norm := norm1358
  time := time1358
  geometry := ⟨(23/40),(776901/1000000),(951931/1000000),(864949/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1358_valid : cell1358.Valid where
  arc := arc085_valid
  norm := norm1358_valid
  time := time1358_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1359 : CellCertificate := {
  arc := arc087
  norm := norm1359
  time := time1359
  geometry := ⟨(93/160),(776901/1000000),(951931/1000000),(864949/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1359_valid : cell1359.Valid where
  arc := arc087_valid
  norm := norm1359_valid
  time := time1359_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

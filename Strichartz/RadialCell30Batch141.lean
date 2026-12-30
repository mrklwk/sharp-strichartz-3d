module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch141
import all Strichartz.RadialEndpoint30NormBatch141
public import Strichartz.RadialAssembly30TimeBatch141
import all Strichartz.RadialAssembly30TimeBatch141

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1410 : CellCertificate := {
  arc := arc019
  norm := norm1410
  time := time1410
  geometry := ⟨(12/25),(715153/1000000),(957653/1000000),(874929/1000000)⟩
  tangent := ⟨131695,31136,105494⟩
}
theorem cell1410_valid : cell1410.Valid where
  arc := arc019_valid
  norm := norm1410_valid
  time := time1410_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1411 : CellCertificate := {
  arc := arc021
  norm := norm1411
  time := time1411
  geometry := ⟨(49/100),(715153/1000000),(957653/1000000),(874929/1000000)⟩
  tangent := ⟨131695,31136,105494⟩
}
theorem cell1411_valid : cell1411.Valid where
  arc := arc021_valid
  norm := norm1411_valid
  time := time1411_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1412 : CellCertificate := {
  arc := arc023
  norm := norm1412
  time := time1412
  geometry := ⟨(99/200),(715153/1000000),(957653/1000000),(874929/1000000)⟩
  tangent := ⟨131695,31136,105494⟩
}
theorem cell1412_valid : cell1412.Valid where
  arc := arc023_valid
  norm := norm1412_valid
  time := time1412_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1413 : CellCertificate := {
  arc := arc025
  norm := norm1413
  time := time1413
  geometry := ⟨(1/2),(715153/1000000),(957653/1000000),(874929/1000000)⟩
  tangent := ⟨131695,31136,105494⟩
}
theorem cell1413_valid : cell1413.Valid where
  arc := arc025_valid
  norm := norm1413_valid
  time := time1413_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1414 : CellCertificate := {
  arc := arc027
  norm := norm1414
  time := time1414
  geometry := ⟨(81/160),(47197/62500),(23869/25000),(872277/1000000)⟩
  tangent := ⟨133645,32100,104477⟩
}
theorem cell1414_valid : cell1414.Valid where
  arc := arc027_valid
  norm := norm1414_valid
  time := time1414_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1415 : CellCertificate := {
  arc := arc031
  norm := norm1415
  time := time1415
  geometry := ⟨(41/80),(47197/62500),(23869/25000),(872277/1000000)⟩
  tangent := ⟨133645,32100,104477⟩
}
theorem cell1415_valid : cell1415.Valid where
  arc := arc031_valid
  norm := norm1415_valid
  time := time1415_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1416 : CellCertificate := {
  arc := arc035
  norm := norm1416
  time := time1416
  geometry := ⟨(83/160),(47197/62500),(23869/25000),(872277/1000000)⟩
  tangent := ⟨133645,32100,104477⟩
}
theorem cell1416_valid : cell1416.Valid where
  arc := arc035_valid
  norm := norm1416_valid
  time := time1416_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1417 : CellCertificate := {
  arc := arc037
  norm := norm1417
  time := time1417
  geometry := ⟨(21/40),(47197/62500),(23869/25000),(872277/1000000)⟩
  tangent := ⟨133645,32100,104477⟩
}
theorem cell1417_valid : cell1417.Valid where
  arc := arc037_valid
  norm := norm1417_valid
  time := time1417_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1418 : CellCertificate := {
  arc := arc039
  norm := norm1418
  time := time1418
  geometry := ⟨(17/32),(47197/62500),(23869/25000),(872277/1000000)⟩
  tangent := ⟨133645,32100,104477⟩
}
theorem cell1418_valid : cell1418.Valid where
  arc := arc039_valid
  norm := norm1418_valid
  time := time1418_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1419 : CellCertificate := {
  arc := arc043
  norm := norm1419
  time := time1419
  geometry := ⟨(43/80),(47197/62500),(23869/25000),(872277/1000000)⟩
  tangent := ⟨133645,32100,104477⟩
}
theorem cell1419_valid : cell1419.Valid where
  arc := arc043_valid
  norm := norm1419_valid
  time := time1419_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch231
import all Strichartz.RadialEndpoint30NormBatch231
public import Strichartz.RadialAssembly30TimeBatch231
import all Strichartz.RadialAssembly30TimeBatch231

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2310 : CellCertificate := {
  arc := arc022
  norm := norm2310
  time := time2310
  geometry := ⟨(49/100),(349879/500000),(979233/1000000),(168717/200000)⟩
  tangent := ⟨145418,38082,98781⟩
}
theorem cell2310_valid : cell2310.Valid where
  arc := arc022_valid
  norm := norm2310_valid
  time := time2310_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2311 : CellCertificate := {
  arc := arc023
  norm := norm2311
  time := time2311
  geometry := ⟨(99/200),(349879/500000),(979233/1000000),(168717/200000)⟩
  tangent := ⟨145418,38082,98781⟩
}
theorem cell2311_valid : cell2311.Valid where
  arc := arc023_valid
  norm := norm2311_valid
  time := time2311_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2312 : CellCertificate := {
  arc := arc025
  norm := norm2312
  time := time2312
  geometry := ⟨(1/2),(349879/500000),(979233/1000000),(168717/200000)⟩
  tangent := ⟨145418,38082,98781⟩
}
theorem cell2312_valid : cell2312.Valid where
  arc := arc025_valid
  norm := norm2312_valid
  time := time2312_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2313 : CellCertificate := {
  arc := arc027
  norm := norm2313
  time := time2313
  geometry := ⟨(81/160),(45509/62500),(976731/1000000),(418929/500000)⟩
  tangent := ⟨145667,38211,98669⟩
}
theorem cell2313_valid : cell2313.Valid where
  arc := arc027_valid
  norm := norm2313_valid
  time := time2313_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2314 : CellCertificate := {
  arc := arc031
  norm := norm2314
  time := time2314
  geometry := ⟨(41/80),(45509/62500),(976731/1000000),(418929/500000)⟩
  tangent := ⟨145667,38211,98669⟩
}
theorem cell2314_valid : cell2314.Valid where
  arc := arc031_valid
  norm := norm2314_valid
  time := time2314_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2315 : CellCertificate := {
  arc := arc035
  norm := norm2315
  time := time2315
  geometry := ⟨(83/160),(45509/62500),(976731/1000000),(418929/500000)⟩
  tangent := ⟨145667,38211,98669⟩
}
theorem cell2315_valid : cell2315.Valid where
  arc := arc035_valid
  norm := norm2315_valid
  time := time2315_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2316 : CellCertificate := {
  arc := arc037
  norm := norm2316
  time := time2316
  geometry := ⟨(21/40),(45509/62500),(976731/1000000),(418929/500000)⟩
  tangent := ⟨145667,38211,98669⟩
}
theorem cell2316_valid : cell2316.Valid where
  arc := arc037_valid
  norm := norm2316_valid
  time := time2316_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2317 : CellCertificate := {
  arc := arc039
  norm := norm2317
  time := time2317
  geometry := ⟨(17/32),(45509/62500),(976731/1000000),(418929/500000)⟩
  tangent := ⟨145667,38211,98669⟩
}
theorem cell2317_valid : cell2317.Valid where
  arc := arc039_valid
  norm := norm2317_valid
  time := time2317_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2318 : CellCertificate := {
  arc := arc043
  norm := norm2318
  time := time2318
  geometry := ⟨(43/80),(45509/62500),(976731/1000000),(418929/500000)⟩
  tangent := ⟨145667,38211,98669⟩
}
theorem cell2318_valid : cell2318.Valid where
  arc := arc043_valid
  norm := norm2318_valid
  time := time2318_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2319 : CellCertificate := {
  arc := arc047
  norm := norm2319
  time := time2319
  geometry := ⟨(87/160),(45509/62500),(976731/1000000),(418929/500000)⟩
  tangent := ⟨145667,38211,98669⟩
}
theorem cell2319_valid : cell2319.Valid where
  arc := arc047_valid
  norm := norm2319_valid
  time := time2319_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

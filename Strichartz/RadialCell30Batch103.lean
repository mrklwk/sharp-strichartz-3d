module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch103
import all Strichartz.RadialEndpoint30NormBatch103
public import Strichartz.RadialAssembly30TimeBatch103
import all Strichartz.RadialAssembly30TimeBatch103

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1030 : CellCertificate := {
  arc := arc080
  norm := norm1030
  time := time1030
  geometry := ⟨(9/16),(194061/250000),(239517/250000),(857951/1000000)⟩
  tangent := ⟨135635,33092,103463⟩
}
theorem cell1030_valid : cell1030.Valid where
  arc := arc080_valid
  norm := norm1030_valid
  time := time1030_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1031 : CellCertificate := {
  arc := arc082
  norm := norm1031
  time := time1031
  geometry := ⟨(28281/50000),(194061/250000),(239517/250000),(857951/1000000)⟩
  tangent := ⟨135635,33092,103463⟩
}
theorem cell1031_valid : cell1031.Valid where
  arc := arc082_valid
  norm := norm1031_valid
  time := time1031_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1032 : CellCertificate := {
  arc := arc084
  norm := norm1032
  time := time1032
  geometry := ⟨(91/160),(194061/250000),(239517/250000),(857951/1000000)⟩
  tangent := ⟨135635,33092,103463⟩
}
theorem cell1032_valid : cell1032.Valid where
  arc := arc084_valid
  norm := norm1032_valid
  time := time1032_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1033 : CellCertificate := {
  arc := arc085
  norm := norm1033
  time := time1033
  geometry := ⟨(57187/100000),(194061/250000),(239517/250000),(857951/1000000)⟩
  tangent := ⟨135635,33092,103463⟩
}
theorem cell1033_valid : cell1033.Valid where
  arc := arc085_valid
  norm := norm1033_valid
  time := time1033_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1034 : CellCertificate := {
  arc := arc086
  norm := norm1034
  time := time1034
  geometry := ⟨(23/40),(194061/250000),(239517/250000),(857951/1000000)⟩
  tangent := ⟨135635,33092,103463⟩
}
theorem cell1034_valid : cell1034.Valid where
  arc := arc086_valid
  norm := norm1034_valid
  time := time1034_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1035 : CellCertificate := {
  arc := arc087
  norm := norm1035
  time := time1035
  geometry := ⟨(93/160),(194061/250000),(239517/250000),(857951/1000000)⟩
  tangent := ⟨135635,33092,103463⟩
}
theorem cell1035_valid : cell1035.Valid where
  arc := arc087_valid
  norm := norm1035_valid
  time := time1035_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1036 : CellCertificate := {
  arc := arc089
  norm := norm1036
  time := time1036
  geometry := ⟨(47/80),(194061/250000),(239517/250000),(857951/1000000)⟩
  tangent := ⟨135635,33092,103463⟩
}
theorem cell1036_valid : cell1036.Valid where
  arc := arc089_valid
  norm := norm1036_valid
  time := time1036_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1037 : CellCertificate := {
  arc := arc091
  norm := norm1037
  time := time1037
  geometry := ⟨(19/32),(194061/250000),(239517/250000),(857951/1000000)⟩
  tangent := ⟨135635,33092,103463⟩
}
theorem cell1037_valid : cell1037.Valid where
  arc := arc091_valid
  norm := norm1037_valid
  time := time1037_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1038 : CellCertificate := {
  arc := arc093
  norm := norm1038
  time := time1038
  geometry := ⟨(3/5),(194061/250000),(239517/250000),(857951/1000000)⟩
  tangent := ⟨135635,33092,103463⟩
}
theorem cell1038_valid : cell1038.Valid where
  arc := arc093_valid
  norm := norm1038_valid
  time := time1038_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1039 : CellCertificate := {
  arc := arc095
  norm := norm1039
  time := time1039
  geometry := ⟨(61/100),(403497/500000),(953349/1000000),(10671/12500)⟩
  tangent := ⟨135639,33093,103462⟩
}
theorem cell1039_valid : cell1039.Valid where
  arc := arc095_valid
  norm := norm1039_valid
  time := time1039_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

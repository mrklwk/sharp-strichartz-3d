module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch102
import all Strichartz.RadialEndpoint30NormBatch102
public import Strichartz.RadialAssembly30TimeBatch102
import all Strichartz.RadialAssembly30TimeBatch102

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1020 : CellCertificate := {
  arc := arc049
  norm := norm1020
  time := time1020
  geometry := ⟨(27109/50000),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1020_valid : cell1020.Valid where
  arc := arc049_valid
  norm := norm1020_valid
  time := time1020_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1021 : CellCertificate := {
  arc := arc051
  norm := norm1021
  time := time1021
  geometry := ⟨(87/160),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1021_valid : cell1021.Valid where
  arc := arc051_valid
  norm := norm1021_valid
  time := time1021_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1022 : CellCertificate := {
  arc := arc053
  norm := norm1022
  time := time1022
  geometry := ⟨(54531/100000),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1022_valid : cell1022.Valid where
  arc := arc053_valid
  norm := norm1022_valid
  time := time1022_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1023 : CellCertificate := {
  arc := arc055
  norm := norm1023
  time := time1023
  geometry := ⟨(54687/100000),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1023_valid : cell1023.Valid where
  arc := arc055_valid
  norm := norm1023_valid
  time := time1023_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1024 : CellCertificate := {
  arc := arc059
  norm := norm1024
  time := time1024
  geometry := ⟨(54843/100000),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1024_valid : cell1024.Valid where
  arc := arc059_valid
  norm := norm1024_valid
  time := time1024_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1025 : CellCertificate := {
  arc := arc063
  norm := norm1025
  time := time1025
  geometry := ⟨(11/20),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1025_valid : cell1025.Valid where
  arc := arc063_valid
  norm := norm1025_valid
  time := time1025_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1026 : CellCertificate := {
  arc := arc069
  norm := norm1026
  time := time1026
  geometry := ⟨(13789/25000),(194061/250000),(239517/250000),(857951/1000000)⟩
  tangent := ⟨135635,33092,103463⟩
}
theorem cell1026_valid : cell1026.Valid where
  arc := arc069_valid
  norm := norm1026_valid
  time := time1026_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1027 : CellCertificate := {
  arc := arc073
  norm := norm1027
  time := time1027
  geometry := ⟨(3457/6250),(194061/250000),(239517/250000),(857951/1000000)⟩
  tangent := ⟨135635,33092,103463⟩
}
theorem cell1027_valid : cell1027.Valid where
  arc := arc073_valid
  norm := norm1027_valid
  time := time1027_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1028 : CellCertificate := {
  arc := arc075
  norm := norm1028
  time := time1028
  geometry := ⟨(89/160),(194061/250000),(239517/250000),(857951/1000000)⟩
  tangent := ⟨135635,33092,103463⟩
}
theorem cell1028_valid : cell1028.Valid where
  arc := arc075_valid
  norm := norm1028_valid
  time := time1028_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1029 : CellCertificate := {
  arc := arc078
  norm := norm1029
  time := time1029
  geometry := ⟨(55937/100000),(194061/250000),(239517/250000),(857951/1000000)⟩
  tangent := ⟨135635,33092,103463⟩
}
theorem cell1029_valid : cell1029.Valid where
  arc := arc078_valid
  norm := norm1029_valid
  time := time1029_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

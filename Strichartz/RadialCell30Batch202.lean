module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch202
import all Strichartz.RadialEndpoint30NormBatch202
public import Strichartz.RadialAssembly30TimeBatch202
import all Strichartz.RadialAssembly30TimeBatch202

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2020 : CellCertificate := {
  arc := arc027
  norm := norm2020
  time := time2020
  geometry := ⟨(6289/12500),(748213/1000000),(96487/100000),(54091/62500)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2020_valid : cell2020.Valid where
  arc := arc027_valid
  norm := norm2020_valid
  time := time2020_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2021 : CellCertificate := {
  arc := arc029
  norm := norm2021
  time := time2021
  geometry := ⟨(81/160),(748213/1000000),(96487/100000),(54091/62500)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2021_valid : cell2021.Valid where
  arc := arc029_valid
  norm := norm2021_valid
  time := time2021_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2022 : CellCertificate := {
  arc := arc031
  norm := norm2022
  time := time2022
  geometry := ⟨(50937/100000),(748213/1000000),(96487/100000),(54091/62500)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2022_valid : cell2022.Valid where
  arc := arc031_valid
  norm := norm2022_valid
  time := time2022_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2023 : CellCertificate := {
  arc := arc033
  norm := norm2023
  time := time2023
  geometry := ⟨(41/80),(748213/1000000),(96487/100000),(54091/62500)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2023_valid : cell2023.Valid where
  arc := arc033_valid
  norm := norm2023_valid
  time := time2023_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2024 : CellCertificate := {
  arc := arc035
  norm := norm2024
  time := time2024
  geometry := ⟨(25781/50000),(748213/1000000),(96487/100000),(54091/62500)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2024_valid : cell2024.Valid where
  arc := arc035_valid
  norm := norm2024_valid
  time := time2024_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2025 : CellCertificate := {
  arc := arc036
  norm := norm2025
  time := time2025
  geometry := ⟨(83/160),(748213/1000000),(96487/100000),(54091/62500)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2025_valid : cell2025.Valid where
  arc := arc036_valid
  norm := norm2025_valid
  time := time2025_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2026 : CellCertificate := {
  arc := arc037
  norm := norm2026
  time := time2026
  geometry := ⟨(21/40),(748213/1000000),(96487/100000),(54091/62500)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2026_valid : cell2026.Valid where
  arc := arc037_valid
  norm := norm2026_valid
  time := time2026_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2027 : CellCertificate := {
  arc := arc039
  norm := norm2027
  time := time2027
  geometry := ⟨(17/32),(748213/1000000),(96487/100000),(54091/62500)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2027_valid : cell2027.Valid where
  arc := arc039_valid
  norm := norm2027_valid
  time := time2027_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2028 : CellCertificate := {
  arc := arc043
  norm := norm2028
  time := time2028
  geometry := ⟨(43/80),(748213/1000000),(96487/100000),(54091/62500)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2028_valid : cell2028.Valid where
  arc := arc043_valid
  norm := norm2028_valid
  time := time2028_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2029 : CellCertificate := {
  arc := arc047
  norm := norm2029
  time := time2029
  geometry := ⟨(27031/50000),(748213/1000000),(96487/100000),(54091/62500)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2029_valid : cell2029.Valid where
  arc := arc047_valid
  norm := norm2029_valid
  time := time2029_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

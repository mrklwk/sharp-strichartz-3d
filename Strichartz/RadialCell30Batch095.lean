module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch095
import all Strichartz.RadialEndpoint30NormBatch095
public import Strichartz.RadialAssembly30TimeBatch095
import all Strichartz.RadialAssembly30TimeBatch095

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0950 : CellCertificate := {
  arc := arc027
  norm := norm0950
  time := time0950
  geometry := ⟨(12539/25000),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0950_valid : cell0950.Valid where
  arc := arc027_valid
  norm := norm0950_valid
  time := time0950_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0951 : CellCertificate := {
  arc := arc028
  norm := norm0951
  time := time0951
  geometry := ⟨(6289/12500),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0951_valid : cell0951.Valid where
  arc := arc028_valid
  norm := norm0951_valid
  time := time0951_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0952 : CellCertificate := {
  arc := arc029
  norm := norm0952
  time := time0952
  geometry := ⟨(81/160),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0952_valid : cell0952.Valid where
  arc := arc029_valid
  norm := norm0952_valid
  time := time0952_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0953 : CellCertificate := {
  arc := arc031
  norm := norm0953
  time := time0953
  geometry := ⟨(50937/100000),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0953_valid : cell0953.Valid where
  arc := arc031_valid
  norm := norm0953_valid
  time := time0953_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0954 : CellCertificate := {
  arc := arc033
  norm := norm0954
  time := time0954
  geometry := ⟨(41/80),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0954_valid : cell0954.Valid where
  arc := arc033_valid
  norm := norm0954_valid
  time := time0954_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0955 : CellCertificate := {
  arc := arc035
  norm := norm0955
  time := time0955
  geometry := ⟨(25781/50000),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0955_valid : cell0955.Valid where
  arc := arc035_valid
  norm := norm0955_valid
  time := time0955_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0956 : CellCertificate := {
  arc := arc036
  norm := norm0956
  time := time0956
  geometry := ⟨(83/160),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0956_valid : cell0956.Valid where
  arc := arc036_valid
  norm := norm0956_valid
  time := time0956_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0957 : CellCertificate := {
  arc := arc037
  norm := norm0957
  time := time0957
  geometry := ⟨(52187/100000),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0957_valid : cell0957.Valid where
  arc := arc037_valid
  norm := norm0957_valid
  time := time0957_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0958 : CellCertificate := {
  arc := arc038
  norm := norm0958
  time := time0958
  geometry := ⟨(21/40),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0958_valid : cell0958.Valid where
  arc := arc038_valid
  norm := norm0958_valid
  time := time0958_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0959 : CellCertificate := {
  arc := arc039
  norm := norm0959
  time := time0959
  geometry := ⟨(13203/25000),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0959_valid : cell0959.Valid where
  arc := arc039_valid
  norm := norm0959_valid
  time := time0959_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

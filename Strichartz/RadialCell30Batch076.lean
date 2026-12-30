module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch076
import all Strichartz.RadialEndpoint30NormBatch076
public import Strichartz.RadialAssembly30TimeBatch076
import all Strichartz.RadialAssembly30TimeBatch076

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0760 : CellCertificate := {
  arc := arc073
  norm := norm0760
  time := time0760
  geometry := ⟨(3457/6250),(192839/250000),(239481/250000),(852517/1000000)⟩
  tangent := ⟨120335,25705,111898⟩
}
theorem cell0760_valid : cell0760.Valid where
  arc := arc073_valid
  norm := norm0760_valid
  time := time0760_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0761 : CellCertificate := {
  arc := arc075
  norm := norm0761
  time := time0761
  geometry := ⟨(89/160),(192839/250000),(239481/250000),(852517/1000000)⟩
  tangent := ⟨120335,25705,111898⟩
}
theorem cell0761_valid : cell0761.Valid where
  arc := arc075_valid
  norm := norm0761_valid
  time := time0761_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0762 : CellCertificate := {
  arc := arc078
  norm := norm0762
  time := time0762
  geometry := ⟨(55937/100000),(192839/250000),(239481/250000),(852517/1000000)⟩
  tangent := ⟨120335,25705,111898⟩
}
theorem cell0762_valid : cell0762.Valid where
  arc := arc078_valid
  norm := norm0762_valid
  time := time0762_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0763 : CellCertificate := {
  arc := arc080
  norm := norm0763
  time := time0763
  geometry := ⟨(9/16),(192839/250000),(239481/250000),(852517/1000000)⟩
  tangent := ⟨120335,25705,111898⟩
}
theorem cell0763_valid : cell0763.Valid where
  arc := arc080_valid
  norm := norm0763_valid
  time := time0763_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0764 : CellCertificate := {
  arc := arc082
  norm := norm0764
  time := time0764
  geometry := ⟨(28281/50000),(192839/250000),(239481/250000),(852517/1000000)⟩
  tangent := ⟨120335,25705,111898⟩
}
theorem cell0764_valid : cell0764.Valid where
  arc := arc082_valid
  norm := norm0764_valid
  time := time0764_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0765 : CellCertificate := {
  arc := arc084
  norm := norm0765
  time := time0765
  geometry := ⟨(91/160),(192839/250000),(239481/250000),(852517/1000000)⟩
  tangent := ⟨120335,25705,111898⟩
}
theorem cell0765_valid : cell0765.Valid where
  arc := arc084_valid
  norm := norm0765_valid
  time := time0765_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0766 : CellCertificate := {
  arc := arc085
  norm := norm0766
  time := time0766
  geometry := ⟨(57187/100000),(192839/250000),(239481/250000),(852517/1000000)⟩
  tangent := ⟨120335,25705,111898⟩
}
theorem cell0766_valid : cell0766.Valid where
  arc := arc085_valid
  norm := norm0766_valid
  time := time0766_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0767 : CellCertificate := {
  arc := arc086
  norm := norm0767
  time := time0767
  geometry := ⟨(23/40),(192839/250000),(239481/250000),(852517/1000000)⟩
  tangent := ⟨120335,25705,111898⟩
}
theorem cell0767_valid : cell0767.Valid where
  arc := arc086_valid
  norm := norm0767_valid
  time := time0767_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0768 : CellCertificate := {
  arc := arc087
  norm := norm0768
  time := time0768
  geometry := ⟨(93/160),(192839/250000),(239481/250000),(852517/1000000)⟩
  tangent := ⟨120335,25705,111898⟩
}
theorem cell0768_valid : cell0768.Valid where
  arc := arc087_valid
  norm := norm0768_valid
  time := time0768_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0769 : CellCertificate := {
  arc := arc089
  norm := norm0769
  time := time0769
  geometry := ⟨(47/80),(192839/250000),(239481/250000),(852517/1000000)⟩
  tangent := ⟨120335,25705,111898⟩
}
theorem cell0769_valid : cell0769.Valid where
  arc := arc089_valid
  norm := norm0769_valid
  time := time0769_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

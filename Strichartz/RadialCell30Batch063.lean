module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch063
import all Strichartz.RadialEndpoint30NormBatch063
public import Strichartz.RadialAssembly30TimeBatch063
import all Strichartz.RadialAssembly30TimeBatch063

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0630 : CellCertificate := {
  arc := arc033
  norm := norm0630
  time := time0630
  geometry := ⟨(41/80),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0630_valid : cell0630.Valid where
  arc := arc033_valid
  norm := norm0630_valid
  time := time0630_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0631 : CellCertificate := {
  arc := arc035
  norm := norm0631
  time := time0631
  geometry := ⟨(25781/50000),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0631_valid : cell0631.Valid where
  arc := arc035_valid
  norm := norm0631_valid
  time := time0631_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0632 : CellCertificate := {
  arc := arc036
  norm := norm0632
  time := time0632
  geometry := ⟨(83/160),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0632_valid : cell0632.Valid where
  arc := arc036_valid
  norm := norm0632_valid
  time := time0632_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0633 : CellCertificate := {
  arc := arc037
  norm := norm0633
  time := time0633
  geometry := ⟨(52187/100000),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0633_valid : cell0633.Valid where
  arc := arc037_valid
  norm := norm0633_valid
  time := time0633_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0634 : CellCertificate := {
  arc := arc038
  norm := norm0634
  time := time0634
  geometry := ⟨(21/40),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0634_valid : cell0634.Valid where
  arc := arc038_valid
  norm := norm0634_valid
  time := time0634_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0635 : CellCertificate := {
  arc := arc039
  norm := norm0635
  time := time0635
  geometry := ⟨(13203/25000),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0635_valid : cell0635.Valid where
  arc := arc039_valid
  norm := norm0635_valid
  time := time0635_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0636 : CellCertificate := {
  arc := arc041
  norm := norm0636
  time := time0636
  geometry := ⟨(17/32),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0636_valid : cell0636.Valid where
  arc := arc041_valid
  norm := norm0636_valid
  time := time0636_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0637 : CellCertificate := {
  arc := arc043
  norm := norm0637
  time := time0637
  geometry := ⟨(53437/100000),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0637_valid : cell0637.Valid where
  arc := arc043_valid
  norm := norm0637_valid
  time := time0637_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0638 : CellCertificate := {
  arc := arc045
  norm := norm0638
  time := time0638
  geometry := ⟨(43/80),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0638_valid : cell0638.Valid where
  arc := arc045_valid
  norm := norm0638_valid
  time := time0638_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0639 : CellCertificate := {
  arc := arc047
  norm := norm0639
  time := time0639
  geometry := ⟨(26953/50000),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0639_valid : cell0639.Valid where
  arc := arc047_valid
  norm := norm0639_valid
  time := time0639_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

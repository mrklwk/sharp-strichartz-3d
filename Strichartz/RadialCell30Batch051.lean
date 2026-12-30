module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch051
import all Strichartz.RadialEndpoint30NormBatch051
public import Strichartz.RadialAssembly30TimeBatch051
import all Strichartz.RadialAssembly30TimeBatch051

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0510 : CellCertificate := {
  arc := arc037
  norm := norm0510
  time := time0510
  geometry := ⟨(52187/100000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0510_valid : cell0510.Valid where
  arc := arc037_valid
  norm := norm0510_valid
  time := time0510_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0511 : CellCertificate := {
  arc := arc038
  norm := norm0511
  time := time0511
  geometry := ⟨(21/40),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0511_valid : cell0511.Valid where
  arc := arc038_valid
  norm := norm0511_valid
  time := time0511_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0512 : CellCertificate := {
  arc := arc039
  norm := norm0512
  time := time0512
  geometry := ⟨(13203/25000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0512_valid : cell0512.Valid where
  arc := arc039_valid
  norm := norm0512_valid
  time := time0512_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0513 : CellCertificate := {
  arc := arc041
  norm := norm0513
  time := time0513
  geometry := ⟨(17/32),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0513_valid : cell0513.Valid where
  arc := arc041_valid
  norm := norm0513_valid
  time := time0513_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0514 : CellCertificate := {
  arc := arc043
  norm := norm0514
  time := time0514
  geometry := ⟨(53437/100000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0514_valid : cell0514.Valid where
  arc := arc043_valid
  norm := norm0514_valid
  time := time0514_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0515 : CellCertificate := {
  arc := arc045
  norm := norm0515
  time := time0515
  geometry := ⟨(53593/100000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0515_valid : cell0515.Valid where
  arc := arc045_valid
  norm := norm0515_valid
  time := time0515_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0516 : CellCertificate := {
  arc := arc046
  norm := norm0516
  time := time0516
  geometry := ⟨(43/80),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0516_valid : cell0516.Valid where
  arc := arc046_valid
  norm := norm0516_valid
  time := time0516_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0517 : CellCertificate := {
  arc := arc047
  norm := norm0517
  time := time0517
  geometry := ⟨(26953/50000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0517_valid : cell0517.Valid where
  arc := arc047_valid
  norm := norm0517_valid
  time := time0517_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0518 : CellCertificate := {
  arc := arc048
  norm := norm0518
  time := time0518
  geometry := ⟨(27031/50000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0518_valid : cell0518.Valid where
  arc := arc048_valid
  norm := norm0518_valid
  time := time0518_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0519 : CellCertificate := {
  arc := arc049
  norm := norm0519
  time := time0519
  geometry := ⟨(27109/50000),(734477/1000000),(960281/1000000),(213607/250000)⟩
  tangent := ⟨109840,21014,118668⟩
}
theorem cell0519_valid : cell0519.Valid where
  arc := arc049_valid
  norm := norm0519_valid
  time := time0519_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch069
import all Strichartz.RadialEndpoint30NormBatch069
public import Strichartz.RadialAssembly30TimeBatch069
import all Strichartz.RadialAssembly30TimeBatch069

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0690 : CellCertificate := {
  arc := arc036
  norm := norm0690
  time := time0690
  geometry := ⟨(83/160),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0690_valid : cell0690.Valid where
  arc := arc036_valid
  norm := norm0690_valid
  time := time0690_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0691 : CellCertificate := {
  arc := arc037
  norm := norm0691
  time := time0691
  geometry := ⟨(52187/100000),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0691_valid : cell0691.Valid where
  arc := arc037_valid
  norm := norm0691_valid
  time := time0691_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0692 : CellCertificate := {
  arc := arc038
  norm := norm0692
  time := time0692
  geometry := ⟨(21/40),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0692_valid : cell0692.Valid where
  arc := arc038_valid
  norm := norm0692_valid
  time := time0692_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0693 : CellCertificate := {
  arc := arc039
  norm := norm0693
  time := time0693
  geometry := ⟨(13203/25000),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0693_valid : cell0693.Valid where
  arc := arc039_valid
  norm := norm0693_valid
  time := time0693_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0694 : CellCertificate := {
  arc := arc041
  norm := norm0694
  time := time0694
  geometry := ⟨(17/32),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0694_valid : cell0694.Valid where
  arc := arc041_valid
  norm := norm0694_valid
  time := time0694_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0695 : CellCertificate := {
  arc := arc043
  norm := norm0695
  time := time0695
  geometry := ⟨(53437/100000),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0695_valid : cell0695.Valid where
  arc := arc043_valid
  norm := norm0695_valid
  time := time0695_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0696 : CellCertificate := {
  arc := arc045
  norm := norm0696
  time := time0696
  geometry := ⟨(43/80),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0696_valid : cell0696.Valid where
  arc := arc045_valid
  norm := norm0696_valid
  time := time0696_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0697 : CellCertificate := {
  arc := arc047
  norm := norm0697
  time := time0697
  geometry := ⟨(27031/50000),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0697_valid : cell0697.Valid where
  arc := arc047_valid
  norm := norm0697_valid
  time := time0697_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0698 : CellCertificate := {
  arc := arc049
  norm := norm0698
  time := time0698
  geometry := ⟨(27109/50000),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0698_valid : cell0698.Valid where
  arc := arc049_valid
  norm := norm0698_valid
  time := time0698_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0699 : CellCertificate := {
  arc := arc051
  norm := norm0699
  time := time0699
  geometry := ⟨(87/160),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0699_valid : cell0699.Valid where
  arc := arc051_valid
  norm := norm0699_valid
  time := time0699_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

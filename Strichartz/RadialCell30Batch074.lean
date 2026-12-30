module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch074
import all Strichartz.RadialEndpoint30NormBatch074
public import Strichartz.RadialAssembly30TimeBatch074
import all Strichartz.RadialAssembly30TimeBatch074

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0740 : CellCertificate := {
  arc := arc027
  norm := norm0740
  time := time0740
  geometry := ⟨(6289/12500),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0740_valid : cell0740.Valid where
  arc := arc027_valid
  norm := norm0740_valid
  time := time0740_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0741 : CellCertificate := {
  arc := arc029
  norm := norm0741
  time := time0741
  geometry := ⟨(81/160),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0741_valid : cell0741.Valid where
  arc := arc029_valid
  norm := norm0741_valid
  time := time0741_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0742 : CellCertificate := {
  arc := arc031
  norm := norm0742
  time := time0742
  geometry := ⟨(50937/100000),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0742_valid : cell0742.Valid where
  arc := arc031_valid
  norm := norm0742_valid
  time := time0742_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0743 : CellCertificate := {
  arc := arc033
  norm := norm0743
  time := time0743
  geometry := ⟨(41/80),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0743_valid : cell0743.Valid where
  arc := arc033_valid
  norm := norm0743_valid
  time := time0743_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0744 : CellCertificate := {
  arc := arc035
  norm := norm0744
  time := time0744
  geometry := ⟨(25781/50000),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0744_valid : cell0744.Valid where
  arc := arc035_valid
  norm := norm0744_valid
  time := time0744_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0745 : CellCertificate := {
  arc := arc036
  norm := norm0745
  time := time0745
  geometry := ⟨(83/160),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0745_valid : cell0745.Valid where
  arc := arc036_valid
  norm := norm0745_valid
  time := time0745_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0746 : CellCertificate := {
  arc := arc037
  norm := norm0746
  time := time0746
  geometry := ⟨(52187/100000),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0746_valid : cell0746.Valid where
  arc := arc037_valid
  norm := norm0746_valid
  time := time0746_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0747 : CellCertificate := {
  arc := arc038
  norm := norm0747
  time := time0747
  geometry := ⟨(21/40),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0747_valid : cell0747.Valid where
  arc := arc038_valid
  norm := norm0747_valid
  time := time0747_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0748 : CellCertificate := {
  arc := arc039
  norm := norm0748
  time := time0748
  geometry := ⟨(13203/25000),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0748_valid : cell0748.Valid where
  arc := arc039_valid
  norm := norm0748_valid
  time := time0748_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0749 : CellCertificate := {
  arc := arc041
  norm := norm0749
  time := time0749
  geometry := ⟨(17/32),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0749_valid : cell0749.Valid where
  arc := arc041_valid
  norm := norm0749_valid
  time := time0749_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

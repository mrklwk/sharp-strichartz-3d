module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch075
import all Strichartz.RadialEndpoint30NormBatch075
public import Strichartz.RadialAssembly30TimeBatch075
import all Strichartz.RadialAssembly30TimeBatch075

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0750 : CellCertificate := {
  arc := arc043
  norm := norm0750
  time := time0750
  geometry := ⟨(53437/100000),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0750_valid : cell0750.Valid where
  arc := arc043_valid
  norm := norm0750_valid
  time := time0750_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0751 : CellCertificate := {
  arc := arc045
  norm := norm0751
  time := time0751
  geometry := ⟨(43/80),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0751_valid : cell0751.Valid where
  arc := arc045_valid
  norm := norm0751_valid
  time := time0751_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0752 : CellCertificate := {
  arc := arc047
  norm := norm0752
  time := time0752
  geometry := ⟨(27031/50000),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0752_valid : cell0752.Valid where
  arc := arc047_valid
  norm := norm0752_valid
  time := time0752_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0753 : CellCertificate := {
  arc := arc049
  norm := norm0753
  time := time0753
  geometry := ⟨(27109/50000),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0753_valid : cell0753.Valid where
  arc := arc049_valid
  norm := norm0753_valid
  time := time0753_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0754 : CellCertificate := {
  arc := arc051
  norm := norm0754
  time := time0754
  geometry := ⟨(87/160),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0754_valid : cell0754.Valid where
  arc := arc051_valid
  norm := norm0754_valid
  time := time0754_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0755 : CellCertificate := {
  arc := arc053
  norm := norm0755
  time := time0755
  geometry := ⟨(54531/100000),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0755_valid : cell0755.Valid where
  arc := arc053_valid
  norm := norm0755_valid
  time := time0755_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0756 : CellCertificate := {
  arc := arc055
  norm := norm0756
  time := time0756
  geometry := ⟨(54687/100000),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0756_valid : cell0756.Valid where
  arc := arc055_valid
  norm := norm0756_valid
  time := time0756_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0757 : CellCertificate := {
  arc := arc059
  norm := norm0757
  time := time0757
  geometry := ⟨(54843/100000),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0757_valid : cell0757.Valid where
  arc := arc059_valid
  norm := norm0757_valid
  time := time0757_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0758 : CellCertificate := {
  arc := arc063
  norm := norm0758
  time := time0758
  geometry := ⟨(11/20),(739733/1000000),(38417/40000),(858357/1000000)⟩
  tangent := ⟨120327,25702,111902⟩
}
theorem cell0758_valid : cell0758.Valid where
  arc := arc063_valid
  norm := norm0758_valid
  time := time0758_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0759 : CellCertificate := {
  arc := arc069
  norm := norm0759
  time := time0759
  geometry := ⟨(13789/25000),(192839/250000),(239481/250000),(852517/1000000)⟩
  tangent := ⟨120335,25705,111898⟩
}
theorem cell0759_valid : cell0759.Valid where
  arc := arc069_valid
  norm := norm0759_valid
  time := time0759_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

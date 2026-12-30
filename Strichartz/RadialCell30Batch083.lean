module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch083
import all Strichartz.RadialEndpoint30NormBatch083
public import Strichartz.RadialAssembly30TimeBatch083
import all Strichartz.RadialAssembly30TimeBatch083

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0830 : CellCertificate := {
  arc := arc104
  norm := norm0830
  time := time0830
  geometry := ⟨(17/25),(200931/250000),(953273/1000000),(169831/200000)⟩
  tangent := ⟨122307,26624,110722⟩
}
theorem cell0830_valid : cell0830.Valid where
  arc := arc104_valid
  norm := norm0830_valid
  time := time0830_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0831 : CellCertificate := {
  arc := arc105
  norm := norm0831
  time := time0831
  geometry := ⟨(37/50),(849427/1000000),(472139/500000),(847367/1000000)⟩
  tangent := ⟨122166,26558,110805⟩
}
theorem cell0831_valid : cell0831.Valid where
  arc := arc105_valid
  norm := norm0831_valid
  time := time0831_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0832 : CellCertificate := {
  arc := arc106
  norm := norm0832
  time := time0832
  geometry := ⟨(4/5),(849427/1000000),(472139/500000),(847367/1000000)⟩
  tangent := ⟨122166,26558,110805⟩
}
theorem cell0832_valid : cell0832.Valid where
  arc := arc106_valid
  norm := norm0832_valid
  time := time0832_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0833 : CellCertificate := {
  arc := arc107
  norm := norm0833
  time := time0833
  geometry := ⟨1,(69/100),(116269/125000),(425923/500000)⟩
  tangent := ⟨122166,26558,110805⟩
}
theorem cell0833_valid : cell0833.Valid where
  arc := arc107_valid
  norm := norm0833_valid
  time := time0833_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0834 : CellCertificate := {
  arc := arc000
  norm := norm0834
  time := time0834
  geometry := ⟨(41/200),(264031/500000),(4811/5000),(13288/15625)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0834_valid : cell0834.Valid where
  arc := arc000_valid
  norm := norm0834_valid
  time := time0834_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0835 : CellCertificate := {
  arc := arc004
  norm := norm0835
  time := time0835
  geometry := ⟨(41/100),(264031/500000),(4811/5000),(13288/15625)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0835_valid : cell0835.Valid where
  arc := arc004_valid
  norm := norm0835_valid
  time := time0835_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0836 : CellCertificate := {
  arc := arc009
  norm := norm0836
  time := time0836
  geometry := ⟨(87/200),(69877/125000),(191581/200000),(218777/250000)⟩
  tangent := ⟨120329,25703,111900⟩
}
theorem cell0836_valid : cell0836.Valid where
  arc := arc009_valid
  norm := norm0836_valid
  time := time0836_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0837 : CellCertificate := {
  arc := arc012
  norm := norm0837
  time := time0837
  geometry := ⟨(179/400),(69877/125000),(191581/200000),(218777/250000)⟩
  tangent := ⟨120329,25703,111900⟩
}
theorem cell0837_valid : cell0837.Valid where
  arc := arc012_valid
  norm := norm0837_valid
  time := time0837_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0838 : CellCertificate := {
  arc := arc014
  norm := norm0838
  time := time0838
  geometry := ⟨(23/50),(69877/125000),(191581/200000),(218777/250000)⟩
  tangent := ⟨120329,25703,111900⟩
}
theorem cell0838_valid : cell0838.Valid where
  arc := arc014_valid
  norm := norm0838_valid
  time := time0838_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0839 : CellCertificate := {
  arc := arc017
  norm := norm0839
  time := time0839
  geometry := ⟨(47/100),(340961/500000),(480223/500000),(869203/1000000)⟩
  tangent := ⟨125895,28322,108656⟩
}
theorem cell0839_valid : cell0839.Valid where
  arc := arc017_valid
  norm := norm0839_valid
  time := time0839_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

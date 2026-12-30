module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch107
import all Strichartz.RadialEndpoint30NormBatch107
public import Strichartz.RadialAssembly30TimeBatch107
import all Strichartz.RadialAssembly30TimeBatch107

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1070 : CellCertificate := {
  arc := arc038
  norm := norm1070
  time := time1070
  geometry := ⟨(21/40),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1070_valid : cell1070.Valid where
  arc := arc038_valid
  norm := norm1070_valid
  time := time1070_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1071 : CellCertificate := {
  arc := arc039
  norm := norm1071
  time := time1071
  geometry := ⟨(13203/25000),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1071_valid : cell1071.Valid where
  arc := arc039_valid
  norm := norm1071_valid
  time := time1071_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1072 : CellCertificate := {
  arc := arc041
  norm := norm1072
  time := time1072
  geometry := ⟨(17/32),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1072_valid : cell1072.Valid where
  arc := arc041_valid
  norm := norm1072_valid
  time := time1072_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1073 : CellCertificate := {
  arc := arc043
  norm := norm1073
  time := time1073
  geometry := ⟨(53437/100000),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1073_valid : cell1073.Valid where
  arc := arc043_valid
  norm := norm1073_valid
  time := time1073_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1074 : CellCertificate := {
  arc := arc045
  norm := norm1074
  time := time1074
  geometry := ⟨(53593/100000),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1074_valid : cell1074.Valid where
  arc := arc045_valid
  norm := norm1074_valid
  time := time1074_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1075 : CellCertificate := {
  arc := arc046
  norm := norm1075
  time := time1075
  geometry := ⟨(43/80),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1075_valid : cell1075.Valid where
  arc := arc046_valid
  norm := norm1075_valid
  time := time1075_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1076 : CellCertificate := {
  arc := arc047
  norm := norm1076
  time := time1076
  geometry := ⟨(26953/50000),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1076_valid : cell1076.Valid where
  arc := arc047_valid
  norm := norm1076_valid
  time := time1076_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1077 : CellCertificate := {
  arc := arc048
  norm := norm1077
  time := time1077
  geometry := ⟨(27031/50000),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1077_valid : cell1077.Valid where
  arc := arc048_valid
  norm := norm1077_valid
  time := time1077_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1078 : CellCertificate := {
  arc := arc049
  norm := norm1078
  time := time1078
  geometry := ⟨(27109/50000),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1078_valid : cell1078.Valid where
  arc := arc049_valid
  norm := norm1078_valid
  time := time1078_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1079 : CellCertificate := {
  arc := arc051
  norm := norm1079
  time := time1079
  geometry := ⟨(87/160),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1079_valid : cell1079.Valid where
  arc := arc051_valid
  norm := norm1079_valid
  time := time1079_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

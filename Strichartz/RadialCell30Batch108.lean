module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch108
import all Strichartz.RadialEndpoint30NormBatch108
public import Strichartz.RadialAssembly30TimeBatch108
import all Strichartz.RadialAssembly30TimeBatch108

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1080 : CellCertificate := {
  arc := arc053
  norm := norm1080
  time := time1080
  geometry := ⟨(54531/100000),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1080_valid : cell1080.Valid where
  arc := arc053_valid
  norm := norm1080_valid
  time := time1080_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1081 : CellCertificate := {
  arc := arc055
  norm := norm1081
  time := time1081
  geometry := ⟨(54687/100000),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1081_valid : cell1081.Valid where
  arc := arc055_valid
  norm := norm1081_valid
  time := time1081_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1082 : CellCertificate := {
  arc := arc059
  norm := norm1082
  time := time1082
  geometry := ⟨(54843/100000),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1082_valid : cell1082.Valid where
  arc := arc059_valid
  norm := norm1082_valid
  time := time1082_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1083 : CellCertificate := {
  arc := arc063
  norm := norm1083
  time := time1083
  geometry := ⟨(54921/100000),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1083_valid : cell1083.Valid where
  arc := arc063_valid
  norm := norm1083_valid
  time := time1083_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1084 : CellCertificate := {
  arc := arc065
  norm := norm1084
  time := time1084
  geometry := ⟨(11/20),(37341/50000),(24017/25000),(172929/200000)⟩
  tangent := ⟨137924,34244,102321⟩
}
theorem cell1084_valid : cell1084.Valid where
  arc := arc065_valid
  norm := norm1084_valid
  time := time1084_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1085 : CellCertificate := {
  arc := arc069
  norm := norm1085
  time := time1085
  geometry := ⟨(13789/25000),(388613/500000),(479047/500000),(859107/1000000)⟩
  tangent := ⟨138620,34597,101979⟩
}
theorem cell1085_valid : cell1085.Valid where
  arc := arc069_valid
  norm := norm1085_valid
  time := time1085_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1086 : CellCertificate := {
  arc := arc073
  norm := norm1086
  time := time1086
  geometry := ⟨(3457/6250),(388613/500000),(479047/500000),(859107/1000000)⟩
  tangent := ⟨138620,34597,101979⟩
}
theorem cell1086_valid : cell1086.Valid where
  arc := arc073_valid
  norm := norm1086_valid
  time := time1086_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1087 : CellCertificate := {
  arc := arc075
  norm := norm1087
  time := time1087
  geometry := ⟨(89/160),(388613/500000),(479047/500000),(859107/1000000)⟩
  tangent := ⟨138620,34597,101979⟩
}
theorem cell1087_valid : cell1087.Valid where
  arc := arc075_valid
  norm := norm1087_valid
  time := time1087_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1088 : CellCertificate := {
  arc := arc078
  norm := norm1088
  time := time1088
  geometry := ⟨(55937/100000),(388613/500000),(479047/500000),(859107/1000000)⟩
  tangent := ⟨138620,34597,101979⟩
}
theorem cell1088_valid : cell1088.Valid where
  arc := arc078_valid
  norm := norm1088_valid
  time := time1088_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1089 : CellCertificate := {
  arc := arc080
  norm := norm1089
  time := time1089
  geometry := ⟨(9/16),(388613/500000),(479047/500000),(859107/1000000)⟩
  tangent := ⟨138620,34597,101979⟩
}
theorem cell1089_valid : cell1089.Valid where
  arc := arc080_valid
  norm := norm1089_valid
  time := time1089_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

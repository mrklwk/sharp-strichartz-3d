module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch115
import all Strichartz.RadialEndpoint30NormBatch115
public import Strichartz.RadialAssembly30TimeBatch115
import all Strichartz.RadialAssembly30TimeBatch115

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1150 : CellCertificate := {
  arc := arc065
  norm := norm1150
  time := time1150
  geometry := ⟨(11/20),(748079/1000000),(480343/500000),(865731/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1150_valid : cell1150.Valid where
  arc := arc065_valid
  norm := norm1150_valid
  time := time1150_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1151 : CellCertificate := {
  arc := arc069
  norm := norm1151
  time := time1151
  geometry := ⟨(13789/25000),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1151_valid : cell1151.Valid where
  arc := arc069_valid
  norm := norm1151_valid
  time := time1151_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1152 : CellCertificate := {
  arc := arc073
  norm := norm1152
  time := time1152
  geometry := ⟨(3457/6250),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1152_valid : cell1152.Valid where
  arc := arc073_valid
  norm := norm1152_valid
  time := time1152_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1153 : CellCertificate := {
  arc := arc075
  norm := norm1153
  time := time1153
  geometry := ⟨(13867/25000),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1153_valid : cell1153.Valid where
  arc := arc075_valid
  norm := norm1153_valid
  time := time1153_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1154 : CellCertificate := {
  arc := arc077
  norm := norm1154
  time := time1154
  geometry := ⟨(89/160),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1154_valid : cell1154.Valid where
  arc := arc077_valid
  norm := norm1154_valid
  time := time1154_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1155 : CellCertificate := {
  arc := arc078
  norm := norm1155
  time := time1155
  geometry := ⟨(55937/100000),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1155_valid : cell1155.Valid where
  arc := arc078_valid
  norm := norm1155_valid
  time := time1155_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1156 : CellCertificate := {
  arc := arc080
  norm := norm1156
  time := time1156
  geometry := ⟨(9/16),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1156_valid : cell1156.Valid where
  arc := arc080_valid
  norm := norm1156_valid
  time := time1156_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1157 : CellCertificate := {
  arc := arc082
  norm := norm1157
  time := time1157
  geometry := ⟨(28281/50000),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1157_valid : cell1157.Valid where
  arc := arc082_valid
  norm := norm1157_valid
  time := time1157_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1158 : CellCertificate := {
  arc := arc084
  norm := norm1158
  time := time1158
  geometry := ⟨(91/160),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1158_valid : cell1158.Valid where
  arc := arc084_valid
  norm := norm1158_valid
  time := time1158_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1159 : CellCertificate := {
  arc := arc085
  norm := norm1159
  time := time1159
  geometry := ⟨(57187/100000),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1159_valid : cell1159.Valid where
  arc := arc085_valid
  norm := norm1159_valid
  time := time1159_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

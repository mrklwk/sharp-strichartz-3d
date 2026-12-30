module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch116
import all Strichartz.RadialEndpoint30NormBatch116
public import Strichartz.RadialAssembly30TimeBatch116
import all Strichartz.RadialAssembly30TimeBatch116

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1160 : CellCertificate := {
  arc := arc086
  norm := norm1160
  time := time1160
  geometry := ⟨(23/40),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1160_valid : cell1160.Valid where
  arc := arc086_valid
  norm := norm1160_valid
  time := time1160_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1161 : CellCertificate := {
  arc := arc087
  norm := norm1161
  time := time1161
  geometry := ⟨(14453/25000),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1161_valid : cell1161.Valid where
  arc := arc087_valid
  norm := norm1161_valid
  time := time1161_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1162 : CellCertificate := {
  arc := arc088
  norm := norm1162
  time := time1162
  geometry := ⟨(93/160),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1162_valid : cell1162.Valid where
  arc := arc088_valid
  norm := norm1162_valid
  time := time1162_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1163 : CellCertificate := {
  arc := arc089
  norm := norm1163
  time := time1163
  geometry := ⟨(47/80),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1163_valid : cell1163.Valid where
  arc := arc089_valid
  norm := norm1163_valid
  time := time1163_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1164 : CellCertificate := {
  arc := arc091
  norm := norm1164
  time := time1164
  geometry := ⟨(29531/50000),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1164_valid : cell1164.Valid where
  arc := arc091_valid
  norm := norm1164_valid
  time := time1164_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1165 : CellCertificate := {
  arc := arc092
  norm := norm1165
  time := time1165
  geometry := ⟨(19/32),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1165_valid : cell1165.Valid where
  arc := arc092_valid
  norm := norm1165_valid
  time := time1165_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1166 : CellCertificate := {
  arc := arc093
  norm := norm1166
  time := time1166
  geometry := ⟨(59687/100000),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1166_valid : cell1166.Valid where
  arc := arc093_valid
  norm := norm1166_valid
  time := time1166_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1167 : CellCertificate := {
  arc := arc094
  norm := norm1167
  time := time1167
  geometry := ⟨(3/5),(389121/500000),(958091/1000000),(860209/1000000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell1167_valid : cell1167.Valid where
  arc := arc094_valid
  norm := norm1167_valid
  time := time1167_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1168 : CellCertificate := {
  arc := arc095
  norm := norm1168
  time := time1168
  geometry := ⟨(121/200),(404463/500000),(476667/500000),(428021/500000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1168_valid : cell1168.Valid where
  arc := arc095_valid
  norm := norm1168_valid
  time := time1168_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1169 : CellCertificate := {
  arc := arc097
  norm := norm1169
  time := time1169
  geometry := ⟨(61/100),(404463/500000),(476667/500000),(428021/500000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1169_valid : cell1169.Valid where
  arc := arc097_valid
  norm := norm1169_valid
  time := time1169_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

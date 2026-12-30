module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch109
import all Strichartz.RadialEndpoint30NormBatch109
public import Strichartz.RadialAssembly30TimeBatch109
import all Strichartz.RadialAssembly30TimeBatch109

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1090 : CellCertificate := {
  arc := arc082
  norm := norm1090
  time := time1090
  geometry := ⟨(28281/50000),(388613/500000),(479047/500000),(859107/1000000)⟩
  tangent := ⟨138620,34597,101979⟩
}
theorem cell1090_valid : cell1090.Valid where
  arc := arc082_valid
  norm := norm1090_valid
  time := time1090_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1091 : CellCertificate := {
  arc := arc084
  norm := norm1091
  time := time1091
  geometry := ⟨(91/160),(388613/500000),(479047/500000),(859107/1000000)⟩
  tangent := ⟨138620,34597,101979⟩
}
theorem cell1091_valid : cell1091.Valid where
  arc := arc084_valid
  norm := norm1091_valid
  time := time1091_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1092 : CellCertificate := {
  arc := arc085
  norm := norm1092
  time := time1092
  geometry := ⟨(57187/100000),(388613/500000),(479047/500000),(859107/1000000)⟩
  tangent := ⟨138620,34597,101979⟩
}
theorem cell1092_valid : cell1092.Valid where
  arc := arc085_valid
  norm := norm1092_valid
  time := time1092_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1093 : CellCertificate := {
  arc := arc086
  norm := norm1093
  time := time1093
  geometry := ⟨(23/40),(388613/500000),(479047/500000),(859107/1000000)⟩
  tangent := ⟨138620,34597,101979⟩
}
theorem cell1093_valid : cell1093.Valid where
  arc := arc086_valid
  norm := norm1093_valid
  time := time1093_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1094 : CellCertificate := {
  arc := arc087
  norm := norm1094
  time := time1094
  geometry := ⟨(93/160),(388613/500000),(479047/500000),(859107/1000000)⟩
  tangent := ⟨138620,34597,101979⟩
}
theorem cell1094_valid : cell1094.Valid where
  arc := arc087_valid
  norm := norm1094_valid
  time := time1094_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1095 : CellCertificate := {
  arc := arc089
  norm := norm1095
  time := time1095
  geometry := ⟨(47/80),(388613/500000),(479047/500000),(859107/1000000)⟩
  tangent := ⟨138620,34597,101979⟩
}
theorem cell1095_valid : cell1095.Valid where
  arc := arc089_valid
  norm := norm1095_valid
  time := time1095_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1096 : CellCertificate := {
  arc := arc091
  norm := norm1096
  time := time1096
  geometry := ⟨(19/32),(388613/500000),(479047/500000),(859107/1000000)⟩
  tangent := ⟨138620,34597,101979⟩
}
theorem cell1096_valid : cell1096.Valid where
  arc := arc091_valid
  norm := norm1096_valid
  time := time1096_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1097 : CellCertificate := {
  arc := arc093
  norm := norm1097
  time := time1097
  geometry := ⟨(59687/100000),(388613/500000),(479047/500000),(859107/1000000)⟩
  tangent := ⟨138620,34597,101979⟩
}
theorem cell1097_valid : cell1097.Valid where
  arc := arc093_valid
  norm := norm1097_valid
  time := time1097_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1098 : CellCertificate := {
  arc := arc094
  norm := norm1098
  time := time1098
  geometry := ⟨(3/5),(388613/500000),(479047/500000),(859107/1000000)⟩
  tangent := ⟨138620,34597,101979⟩
}
theorem cell1098_valid : cell1098.Valid where
  arc := arc094_valid
  norm := norm1098_valid
  time := time1098_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1099 : CellCertificate := {
  arc := arc095
  norm := norm1099
  time := time1099
  geometry := ⟨(121/200),(807957/1000000),(953339/1000000),(17097/20000)⟩
  tangent := ⟨139114,34847,101739⟩
}
theorem cell1099_valid : cell1099.Valid where
  arc := arc095_valid
  norm := norm1099_valid
  time := time1099_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

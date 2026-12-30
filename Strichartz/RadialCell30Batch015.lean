module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch015
import all Strichartz.RadialEndpoint30NormBatch015
public import Strichartz.RadialAssembly30TimeBatch015
import all Strichartz.RadialAssembly30TimeBatch015

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0150 : CellCertificate := {
  arc := arc105
  norm := norm0150
  time := time0150
  geometry := ⟨(4/5),(825279/1000000),(59289/62500),(41129/50000)⟩
  tangent := ⟨102485,17949,124000⟩
}
theorem cell0150_valid : cell0150.Valid where
  arc := arc105_valid
  norm := norm0150_valid
  time := time0150_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0151 : CellCertificate := {
  arc := arc107
  norm := norm0151
  time := time0151
  geometry := ⟨1,(172659/250000),(935307/1000000),(825989/1000000)⟩
  tangent := ⟨102870,18104,123709⟩
}
theorem cell0151_valid : cell0151.Valid where
  arc := arc107_valid
  norm := norm0151_valid
  time := time0151_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0152 : CellCertificate := {
  arc := arc000
  norm := norm0152
  time := time0152
  geometry := ⟨(41/100),(144723/250000),(54433/62500),(840301/1000000)⟩
  tangent := ⟨101676,17622,124627⟩
}
theorem cell0152_valid : cell0152.Valid where
  arc := arc000_valid
  norm := norm0152_valid
  time := time0152_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0153 : CellCertificate := {
  arc := arc009
  norm := norm0153
  time := time0153
  geometry := ⟨(23/50),(558407/1000000),(220581/250000),(10769/12500)⟩
  tangent := ⟨101868,17700,124476⟩
}
theorem cell0153_valid : cell0153.Valid where
  arc := arc009_valid
  norm := norm0153_valid
  time := time0153_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0154 : CellCertificate := {
  arc := arc017
  norm := norm0154
  time := time0154
  geometry := ⟨(1/2),(596309/1000000),(239841/250000),(426971/500000)⟩
  tangent := ⟨103096,18195,123539⟩
}
theorem cell0154_valid : cell0154.Valid where
  arc := arc017_valid
  norm := norm0154_valid
  time := time0154_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0155 : CellCertificate := {
  arc := arc027
  norm := norm0155
  time := time0155
  geometry := ⟨(11/20),(138769/200000),(481087/500000),(840207/1000000)⟩
  tangent := ⟨103243,18254,123430⟩
}
theorem cell0155_valid : cell0155.Valid where
  arc := arc027_valid
  norm := norm0155_valid
  time := time0155_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0156 : CellCertificate := {
  arc := arc069
  norm := norm0156
  time := time0156
  geometry := ⟨(3/5),(738639/1000000),(480281/500000),(104063/125000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0156_valid : cell0156.Valid where
  arc := arc069_valid
  norm := norm0156_valid
  time := time0156_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0157 : CellCertificate := {
  arc := arc095
  norm := norm0157
  time := time0157
  geometry := ⟨(17/25),(387359/500000),(191297/200000),(165353/200000)⟩
  tangent := ⟨103251,18258,123422⟩
}
theorem cell0157_valid : cell0157.Valid where
  arc := arc095_valid
  norm := norm0157_valid
  time := time0157_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0158 : CellCertificate := {
  arc := arc105
  norm := norm0158
  time := time0158
  geometry := ⟨(4/5),(206659/250000),(14816/15625),(205873/250000)⟩
  tangent := ⟨103261,18262,123415⟩
}
theorem cell0158_valid : cell0158.Valid where
  arc := arc105_valid
  norm := norm0158_valid
  time := time0158_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0159 : CellCertificate := {
  arc := arc107
  norm := norm0159
  time := time0159
  geometry := ⟨1,(69/100),(934893/1000000),(826999/1000000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0159_valid : cell0159.Valid where
  arc := arc107_valid
  norm := norm0159_valid
  time := time0159_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

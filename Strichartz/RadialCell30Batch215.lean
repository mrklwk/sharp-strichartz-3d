module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch215
import all Strichartz.RadialEndpoint30NormBatch215
public import Strichartz.RadialAssembly30TimeBatch215
import all Strichartz.RadialAssembly30TimeBatch215

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2150 : CellCertificate := {
  arc := arc023
  norm := norm2150
  time := time2150
  geometry := ⟨(197/400),(710909/1000000),(194453/200000),(2687/3125)⟩
  tangent := ⟨147124,38969,98014⟩
}
theorem cell2150_valid : cell2150.Valid where
  arc := arc023_valid
  norm := norm2150_valid
  time := time2150_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2151 : CellCertificate := {
  arc := arc024
  norm := norm2151
  time := time2151
  geometry := ⟨(99/200),(710909/1000000),(194453/200000),(2687/3125)⟩
  tangent := ⟨147124,38969,98014⟩
}
theorem cell2151_valid : cell2151.Valid where
  arc := arc024_valid
  norm := norm2151_valid
  time := time2151_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2152 : CellCertificate := {
  arc := arc025
  norm := norm2152
  time := time2152
  geometry := ⟨(199/400),(710909/1000000),(194453/200000),(2687/3125)⟩
  tangent := ⟨147124,38969,98014⟩
}
theorem cell2152_valid : cell2152.Valid where
  arc := arc025_valid
  norm := norm2152_valid
  time := time2152_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2153 : CellCertificate := {
  arc := arc026
  norm := norm2153
  time := time2153
  geometry := ⟨(1/2),(710909/1000000),(194453/200000),(2687/3125)⟩
  tangent := ⟨147124,38969,98014⟩
}
theorem cell2153_valid : cell2153.Valid where
  arc := arc026_valid
  norm := norm2153_valid
  time := time2153_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2154 : CellCertificate := {
  arc := arc027
  norm := norm2154
  time := time2154
  geometry := ⟨(6289/12500),(738707/1000000),(970079/1000000),(34161/40000)⟩
  tangent := ⟨147480,39155,97855⟩
}
theorem cell2154_valid : cell2154.Valid where
  arc := arc027_valid
  norm := norm2154_valid
  time := time2154_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2155 : CellCertificate := {
  arc := arc029
  norm := norm2155
  time := time2155
  geometry := ⟨(81/160),(738707/1000000),(970079/1000000),(34161/40000)⟩
  tangent := ⟨147480,39155,97855⟩
}
theorem cell2155_valid : cell2155.Valid where
  arc := arc029_valid
  norm := norm2155_valid
  time := time2155_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2156 : CellCertificate := {
  arc := arc031
  norm := norm2156
  time := time2156
  geometry := ⟨(50937/100000),(738707/1000000),(970079/1000000),(34161/40000)⟩
  tangent := ⟨147480,39155,97855⟩
}
theorem cell2156_valid : cell2156.Valid where
  arc := arc031_valid
  norm := norm2156_valid
  time := time2156_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2157 : CellCertificate := {
  arc := arc033
  norm := norm2157
  time := time2157
  geometry := ⟨(41/80),(738707/1000000),(970079/1000000),(34161/40000)⟩
  tangent := ⟨147480,39155,97855⟩
}
theorem cell2157_valid : cell2157.Valid where
  arc := arc033_valid
  norm := norm2157_valid
  time := time2157_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2158 : CellCertificate := {
  arc := arc035
  norm := norm2158
  time := time2158
  geometry := ⟨(83/160),(738707/1000000),(970079/1000000),(34161/40000)⟩
  tangent := ⟨147480,39155,97855⟩
}
theorem cell2158_valid : cell2158.Valid where
  arc := arc035_valid
  norm := norm2158_valid
  time := time2158_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2159 : CellCertificate := {
  arc := arc037
  norm := norm2159
  time := time2159
  geometry := ⟨(21/40),(738707/1000000),(970079/1000000),(34161/40000)⟩
  tangent := ⟨147480,39155,97855⟩
}
theorem cell2159_valid : cell2159.Valid where
  arc := arc037_valid
  norm := norm2159_valid
  time := time2159_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

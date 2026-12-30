module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch227
import all Strichartz.RadialEndpoint30NormBatch227
public import Strichartz.RadialAssembly30TimeBatch227
import all Strichartz.RadialAssembly30TimeBatch227

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2270 : CellCertificate := {
  arc := arc020
  norm := norm2270
  time := time2270
  geometry := ⟨(12/25),(351251/500000),(977539/1000000),(847703/1000000)⟩
  tangent := ⟨145772,38266,98620⟩
}
theorem cell2270_valid : cell2270.Valid where
  arc := arc020_valid
  norm := norm2270_valid
  time := time2270_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2271 : CellCertificate := {
  arc := arc021
  norm := norm2271
  time := time2271
  geometry := ⟨(97/200),(351251/500000),(977539/1000000),(847703/1000000)⟩
  tangent := ⟨145772,38266,98620⟩
}
theorem cell2271_valid : cell2271.Valid where
  arc := arc021_valid
  norm := norm2271_valid
  time := time2271_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2272 : CellCertificate := {
  arc := arc022
  norm := norm2272
  time := time2272
  geometry := ⟨(49/100),(351251/500000),(977539/1000000),(847703/1000000)⟩
  tangent := ⟨145772,38266,98620⟩
}
theorem cell2272_valid : cell2272.Valid where
  arc := arc022_valid
  norm := norm2272_valid
  time := time2272_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2273 : CellCertificate := {
  arc := arc023
  norm := norm2273
  time := time2273
  geometry := ⟨(99/200),(351251/500000),(977539/1000000),(847703/1000000)⟩
  tangent := ⟨145772,38266,98620⟩
}
theorem cell2273_valid : cell2273.Valid where
  arc := arc023_valid
  norm := norm2273_valid
  time := time2273_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2274 : CellCertificate := {
  arc := arc025
  norm := norm2274
  time := time2274
  geometry := ⟨(1/2),(351251/500000),(977539/1000000),(847703/1000000)⟩
  tangent := ⟨145772,38266,98620⟩
}
theorem cell2274_valid : cell2274.Valid where
  arc := arc025_valid
  norm := norm2274_valid
  time := time2274_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2275 : CellCertificate := {
  arc := arc027
  norm := norm2275
  time := time2275
  geometry := ⟨(81/160),(182609/250000),(121889/125000),(842021/1000000)⟩
  tangent := ⟨146056,38413,98493⟩
}
theorem cell2275_valid : cell2275.Valid where
  arc := arc027_valid
  norm := norm2275_valid
  time := time2275_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2276 : CellCertificate := {
  arc := arc031
  norm := norm2276
  time := time2276
  geometry := ⟨(41/80),(182609/250000),(121889/125000),(842021/1000000)⟩
  tangent := ⟨146056,38413,98493⟩
}
theorem cell2276_valid : cell2276.Valid where
  arc := arc031_valid
  norm := norm2276_valid
  time := time2276_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2277 : CellCertificate := {
  arc := arc035
  norm := norm2277
  time := time2277
  geometry := ⟨(83/160),(182609/250000),(121889/125000),(842021/1000000)⟩
  tangent := ⟨146056,38413,98493⟩
}
theorem cell2277_valid : cell2277.Valid where
  arc := arc035_valid
  norm := norm2277_valid
  time := time2277_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2278 : CellCertificate := {
  arc := arc037
  norm := norm2278
  time := time2278
  geometry := ⟨(21/40),(182609/250000),(121889/125000),(842021/1000000)⟩
  tangent := ⟨146056,38413,98493⟩
}
theorem cell2278_valid : cell2278.Valid where
  arc := arc037_valid
  norm := norm2278_valid
  time := time2278_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2279 : CellCertificate := {
  arc := arc039
  norm := norm2279
  time := time2279
  geometry := ⟨(17/32),(182609/250000),(121889/125000),(842021/1000000)⟩
  tangent := ⟨146056,38413,98493⟩
}
theorem cell2279_valid : cell2279.Valid where
  arc := arc039_valid
  norm := norm2279_valid
  time := time2279_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

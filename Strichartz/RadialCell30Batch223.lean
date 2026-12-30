module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch223
import all Strichartz.RadialEndpoint30NormBatch223
public import Strichartz.RadialAssembly30TimeBatch223
import all Strichartz.RadialAssembly30TimeBatch223

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2230 : CellCertificate := {
  arc := arc020
  norm := norm2230
  time := time2230
  geometry := ⟨(12/25),(705071/1000000),(487917/500000),(851859/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell2230_valid : cell2230.Valid where
  arc := arc020_valid
  norm := norm2230_valid
  time := time2230_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2231 : CellCertificate := {
  arc := arc021
  norm := norm2231
  time := time2231
  geometry := ⟨(97/200),(705071/1000000),(487917/500000),(851859/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell2231_valid : cell2231.Valid where
  arc := arc021_valid
  norm := norm2231_valid
  time := time2231_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2232 : CellCertificate := {
  arc := arc022
  norm := norm2232
  time := time2232
  geometry := ⟨(49/100),(705071/1000000),(487917/500000),(851859/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell2232_valid : cell2232.Valid where
  arc := arc022_valid
  norm := norm2232_valid
  time := time2232_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2233 : CellCertificate := {
  arc := arc023
  norm := norm2233
  time := time2233
  geometry := ⟨(99/200),(705071/1000000),(487917/500000),(851859/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell2233_valid : cell2233.Valid where
  arc := arc023_valid
  norm := norm2233_valid
  time := time2233_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2234 : CellCertificate := {
  arc := arc025
  norm := norm2234
  time := time2234
  geometry := ⟨(199/400),(705071/1000000),(487917/500000),(851859/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell2234_valid : cell2234.Valid where
  arc := arc025_valid
  norm := norm2234_valid
  time := time2234_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2235 : CellCertificate := {
  arc := arc026
  norm := norm2235
  time := time2235
  geometry := ⟨(1/2),(705071/1000000),(487917/500000),(851859/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell2235_valid : cell2235.Valid where
  arc := arc026_valid
  norm := norm2235_valid
  time := time2235_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2236 : CellCertificate := {
  arc := arc027
  norm := norm2236
  time := time2236
  geometry := ⟨(6289/12500),(732991/1000000),(486727/500000),(84609/100000)⟩
  tangent := ⟨146588,38690,98253⟩
}
theorem cell2236_valid : cell2236.Valid where
  arc := arc027_valid
  norm := norm2236_valid
  time := time2236_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2237 : CellCertificate := {
  arc := arc029
  norm := norm2237
  time := time2237
  geometry := ⟨(81/160),(732991/1000000),(486727/500000),(84609/100000)⟩
  tangent := ⟨146588,38690,98253⟩
}
theorem cell2237_valid : cell2237.Valid where
  arc := arc029_valid
  norm := norm2237_valid
  time := time2237_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2238 : CellCertificate := {
  arc := arc031
  norm := norm2238
  time := time2238
  geometry := ⟨(41/80),(732991/1000000),(486727/500000),(84609/100000)⟩
  tangent := ⟨146588,38690,98253⟩
}
theorem cell2238_valid : cell2238.Valid where
  arc := arc031_valid
  norm := norm2238_valid
  time := time2238_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2239 : CellCertificate := {
  arc := arc035
  norm := norm2239
  time := time2239
  geometry := ⟨(83/160),(732991/1000000),(486727/500000),(84609/100000)⟩
  tangent := ⟨146588,38690,98253⟩
}
theorem cell2239_valid : cell2239.Valid where
  arc := arc035_valid
  norm := norm2239_valid
  time := time2239_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

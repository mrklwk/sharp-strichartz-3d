module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch224
import all Strichartz.RadialEndpoint30NormBatch224
public import Strichartz.RadialAssembly30TimeBatch224
import all Strichartz.RadialAssembly30TimeBatch224

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2240 : CellCertificate := {
  arc := arc037
  norm := norm2240
  time := time2240
  geometry := ⟨(21/40),(732991/1000000),(486727/500000),(84609/100000)⟩
  tangent := ⟨146588,38690,98253⟩
}
theorem cell2240_valid : cell2240.Valid where
  arc := arc037_valid
  norm := norm2240_valid
  time := time2240_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2241 : CellCertificate := {
  arc := arc039
  norm := norm2241
  time := time2241
  geometry := ⟨(17/32),(732991/1000000),(486727/500000),(84609/100000)⟩
  tangent := ⟨146588,38690,98253⟩
}
theorem cell2241_valid : cell2241.Valid where
  arc := arc039_valid
  norm := norm2241_valid
  time := time2241_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2242 : CellCertificate := {
  arc := arc043
  norm := norm2242
  time := time2242
  geometry := ⟨(43/80),(732991/1000000),(486727/500000),(84609/100000)⟩
  tangent := ⟨146588,38690,98253⟩
}
theorem cell2242_valid : cell2242.Valid where
  arc := arc043_valid
  norm := norm2242_valid
  time := time2242_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2243 : CellCertificate := {
  arc := arc047
  norm := norm2243
  time := time2243
  geometry := ⟨(87/160),(732991/1000000),(486727/500000),(84609/100000)⟩
  tangent := ⟨146588,38690,98253⟩
}
theorem cell2243_valid : cell2243.Valid where
  arc := arc047_valid
  norm := norm2243_valid
  time := time2243_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2244 : CellCertificate := {
  arc := arc053
  norm := norm2244
  time := time2244
  geometry := ⟨(11/20),(732991/1000000),(486727/500000),(84609/100000)⟩
  tangent := ⟨146588,38690,98253⟩
}
theorem cell2244_valid : cell2244.Valid where
  arc := arc053_valid
  norm := norm2244_valid
  time := time2244_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2245 : CellCertificate := {
  arc := arc069
  norm := norm2245
  time := time2245
  geometry := ⟨(9/16),(760083/1000000),(484947/500000),(841647/1000000)⟩
  tangent := ⟨146970,38889,98082⟩
}
theorem cell2245_valid : cell2245.Valid where
  arc := arc069_valid
  norm := norm2245_valid
  time := time2245_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2246 : CellCertificate := {
  arc := arc082
  norm := norm2246
  time := time2246
  geometry := ⟨(23/40),(760083/1000000),(484947/500000),(841647/1000000)⟩
  tangent := ⟨146970,38889,98082⟩
}
theorem cell2246_valid : cell2246.Valid where
  arc := arc082_valid
  norm := norm2246_valid
  time := time2246_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2247 : CellCertificate := {
  arc := arc087
  norm := norm2247
  time := time2247
  geometry := ⟨(47/80),(760083/1000000),(484947/500000),(841647/1000000)⟩
  tangent := ⟨146970,38889,98082⟩
}
theorem cell2247_valid : cell2247.Valid where
  arc := arc087_valid
  norm := norm2247_valid
  time := time2247_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2248 : CellCertificate := {
  arc := arc091
  norm := norm2248
  time := time2248
  geometry := ⟨(3/5),(760083/1000000),(484947/500000),(841647/1000000)⟩
  tangent := ⟨146970,38889,98082⟩
}
theorem cell2248_valid : cell2248.Valid where
  arc := arc091_valid
  norm := norm2248_valid
  time := time2248_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2249 : CellCertificate := {
  arc := arc095
  norm := norm2249
  time := time2249
  geometry := ⟨(16/25),(798119/1000000),(30137/31250),(419127/500000)⟩
  tangent := ⟨147231,39025,97966⟩
}
theorem cell2249_valid : cell2249.Valid where
  arc := arc095_valid
  norm := norm2249_valid
  time := time2249_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

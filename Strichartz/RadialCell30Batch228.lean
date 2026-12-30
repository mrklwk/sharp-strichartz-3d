module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch228
import all Strichartz.RadialEndpoint30NormBatch228
public import Strichartz.RadialAssembly30TimeBatch228
import all Strichartz.RadialAssembly30TimeBatch228

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2280 : CellCertificate := {
  arc := arc043
  norm := norm2280
  time := time2280
  geometry := ⟨(43/80),(182609/250000),(121889/125000),(842021/1000000)⟩
  tangent := ⟨146056,38413,98493⟩
}
theorem cell2280_valid : cell2280.Valid where
  arc := arc043_valid
  norm := norm2280_valid
  time := time2280_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2281 : CellCertificate := {
  arc := arc047
  norm := norm2281
  time := time2281
  geometry := ⟨(87/160),(182609/250000),(121889/125000),(842021/1000000)⟩
  tangent := ⟨146056,38413,98493⟩
}
theorem cell2281_valid : cell2281.Valid where
  arc := arc047_valid
  norm := norm2281_valid
  time := time2281_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2282 : CellCertificate := {
  arc := arc053
  norm := norm2282
  time := time2282
  geometry := ⟨(11/20),(182609/250000),(121889/125000),(842021/1000000)⟩
  tangent := ⟨146056,38413,98493⟩
}
theorem cell2282_valid : cell2282.Valid where
  arc := arc053_valid
  norm := norm2282_valid
  time := time2282_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2283 : CellCertificate := {
  arc := arc069
  norm := norm2283
  time := time2283
  geometry := ⟨(9/16),(94821/125000),(971499/1000000),(837577/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2283_valid : cell2283.Valid where
  arc := arc069_valid
  norm := norm2283_valid
  time := time2283_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2284 : CellCertificate := {
  arc := arc082
  norm := norm2284
  time := time2284
  geometry := ⟨(23/40),(94821/125000),(971499/1000000),(837577/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2284_valid : cell2284.Valid where
  arc := arc082_valid
  norm := norm2284_valid
  time := time2284_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2285 : CellCertificate := {
  arc := arc087
  norm := norm2285
  time := time2285
  geometry := ⟨(47/80),(94821/125000),(971499/1000000),(837577/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2285_valid : cell2285.Valid where
  arc := arc087_valid
  norm := norm2285_valid
  time := time2285_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2286 : CellCertificate := {
  arc := arc091
  norm := norm2286
  time := time2286
  geometry := ⟨(3/5),(94821/125000),(971499/1000000),(837577/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2286_valid : cell2286.Valid where
  arc := arc091_valid
  norm := norm2286_valid
  time := time2286_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2287 : CellCertificate := {
  arc := arc095
  norm := norm2287
  time := time2287
  geometry := ⟨(16/25),(399241/500000),(48303/50000),(104267/125000)⟩
  tangent := ⟨146613,38703,98242⟩
}
theorem cell2287_valid : cell2287.Valid where
  arc := arc095_valid
  norm := norm2287_valid
  time := time2287_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2288 : CellCertificate := {
  arc := arc102
  norm := norm2288
  time := time2288
  geometry := ⟨(17/25),(399241/500000),(48303/50000),(104267/125000)⟩
  tangent := ⟨146613,38703,98242⟩
}
theorem cell2288_valid : cell2288.Valid where
  arc := arc102_valid
  norm := norm2288_valid
  time := time2288_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2289 : CellCertificate := {
  arc := arc105
  norm := norm2289
  time := time2289
  geometry := ⟨(4/5),(867449/1000000),(478217/500000),(416819/500000)⟩
  tangent := ⟨147141,38978,98006⟩
}
theorem cell2289_valid : cell2289.Valid where
  arc := arc105_valid
  norm := norm2289_valid
  time := time2289_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

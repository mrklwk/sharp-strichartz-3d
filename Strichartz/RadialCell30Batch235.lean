module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch235
import all Strichartz.RadialEndpoint30NormBatch235
public import Strichartz.RadialAssembly30TimeBatch235
import all Strichartz.RadialAssembly30TimeBatch235

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2350 : CellCertificate := {
  arc := arc027
  norm := norm2350
  time := time2350
  geometry := ⟨(81/160),(363097/500000),(978339/1000000),(416853/500000)⟩
  tangent := ⟨145185,37961,98887⟩
}
theorem cell2350_valid : cell2350.Valid where
  arc := arc027_valid
  norm := norm2350_valid
  time := time2350_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2351 : CellCertificate := {
  arc := arc031
  norm := norm2351
  time := time2351
  geometry := ⟨(41/80),(363097/500000),(978339/1000000),(416853/500000)⟩
  tangent := ⟨145185,37961,98887⟩
}
theorem cell2351_valid : cell2351.Valid where
  arc := arc031_valid
  norm := norm2351_valid
  time := time2351_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2352 : CellCertificate := {
  arc := arc035
  norm := norm2352
  time := time2352
  geometry := ⟨(83/160),(363097/500000),(978339/1000000),(416853/500000)⟩
  tangent := ⟨145185,37961,98887⟩
}
theorem cell2352_valid : cell2352.Valid where
  arc := arc035_valid
  norm := norm2352_valid
  time := time2352_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2353 : CellCertificate := {
  arc := arc037
  norm := norm2353
  time := time2353
  geometry := ⟨(21/40),(363097/500000),(978339/1000000),(416853/500000)⟩
  tangent := ⟨145185,37961,98887⟩
}
theorem cell2353_valid : cell2353.Valid where
  arc := arc037_valid
  norm := norm2353_valid
  time := time2353_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2354 : CellCertificate := {
  arc := arc039
  norm := norm2354
  time := time2354
  geometry := ⟨(17/32),(363097/500000),(978339/1000000),(416853/500000)⟩
  tangent := ⟨145185,37961,98887⟩
}
theorem cell2354_valid : cell2354.Valid where
  arc := arc039_valid
  norm := norm2354_valid
  time := time2354_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2355 : CellCertificate := {
  arc := arc043
  norm := norm2355
  time := time2355
  geometry := ⟨(43/80),(363097/500000),(978339/1000000),(416853/500000)⟩
  tangent := ⟨145185,37961,98887⟩
}
theorem cell2355_valid : cell2355.Valid where
  arc := arc043_valid
  norm := norm2355_valid
  time := time2355_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2356 : CellCertificate := {
  arc := arc047
  norm := norm2356
  time := time2356
  geometry := ⟨(87/160),(363097/500000),(978339/1000000),(416853/500000)⟩
  tangent := ⟨145185,37961,98887⟩
}
theorem cell2356_valid : cell2356.Valid where
  arc := arc047_valid
  norm := norm2356_valid
  time := time2356_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2357 : CellCertificate := {
  arc := arc053
  norm := norm2357
  time := time2357
  geometry := ⟨(11/20),(363097/500000),(978339/1000000),(416853/500000)⟩
  tangent := ⟨145185,37961,98887⟩
}
theorem cell2357_valid : cell2357.Valid where
  arc := arc053_valid
  norm := norm2357_valid
  time := time2357_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2358 : CellCertificate := {
  arc := arc069
  norm := norm2358
  time := time2358
  geometry := ⟨(9/16),(189177/250000),(974671/1000000),(414599/500000)⟩
  tangent := ⟨145440,38094,98770⟩
}
theorem cell2358_valid : cell2358.Valid where
  arc := arc069_valid
  norm := norm2358_valid
  time := time2358_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2359 : CellCertificate := {
  arc := arc082
  norm := norm2359
  time := time2359
  geometry := ⟨(23/40),(189177/250000),(974671/1000000),(414599/500000)⟩
  tangent := ⟨145440,38094,98770⟩
}
theorem cell2359_valid : cell2359.Valid where
  arc := arc082_valid
  norm := norm2359_valid
  time := time2359_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

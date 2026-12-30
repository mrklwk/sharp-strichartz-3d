module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch035
import all Strichartz.RadialEndpoint30NormBatch035
public import Strichartz.RadialAssembly30TimeBatch035
import all Strichartz.RadialAssembly30TimeBatch035

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0350 : CellCertificate := {
  arc := arc036
  norm := norm0350
  time := time0350
  geometry := ⟨(83/160),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0350_valid : cell0350.Valid where
  arc := arc036_valid
  norm := norm0350_valid
  time := time0350_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0351 : CellCertificate := {
  arc := arc037
  norm := norm0351
  time := time0351
  geometry := ⟨(52187/100000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0351_valid : cell0351.Valid where
  arc := arc037_valid
  norm := norm0351_valid
  time := time0351_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0352 : CellCertificate := {
  arc := arc038
  norm := norm0352
  time := time0352
  geometry := ⟨(21/40),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0352_valid : cell0352.Valid where
  arc := arc038_valid
  norm := norm0352_valid
  time := time0352_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0353 : CellCertificate := {
  arc := arc039
  norm := norm0353
  time := time0353
  geometry := ⟨(3291/6250),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0353_valid : cell0353.Valid where
  arc := arc039_valid
  norm := norm0353_valid
  time := time0353_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0354 : CellCertificate := {
  arc := arc040
  norm := norm0354
  time := time0354
  geometry := ⟨(13203/25000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0354_valid : cell0354.Valid where
  arc := arc040_valid
  norm := norm0354_valid
  time := time0354_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0355 : CellCertificate := {
  arc := arc041
  norm := norm0355
  time := time0355
  geometry := ⟨(6621/12500),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0355_valid : cell0355.Valid where
  arc := arc041_valid
  norm := norm0355_valid
  time := time0355_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0356 : CellCertificate := {
  arc := arc042
  norm := norm0356
  time := time0356
  geometry := ⟨(17/32),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0356_valid : cell0356.Valid where
  arc := arc042_valid
  norm := norm0356_valid
  time := time0356_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0357 : CellCertificate := {
  arc := arc043
  norm := norm0357
  time := time0357
  geometry := ⟨(53281/100000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0357_valid : cell0357.Valid where
  arc := arc043_valid
  norm := norm0357_valid
  time := time0357_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0358 : CellCertificate := {
  arc := arc044
  norm := norm0358
  time := time0358
  geometry := ⟨(53437/100000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0358_valid : cell0358.Valid where
  arc := arc044_valid
  norm := norm0358_valid
  time := time0358_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0359 : CellCertificate := {
  arc := arc045
  norm := norm0359
  time := time0359
  geometry := ⟨(53593/100000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0359_valid : cell0359.Valid where
  arc := arc045_valid
  norm := norm0359_valid
  time := time0359_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

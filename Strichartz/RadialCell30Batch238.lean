module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch238
import all Strichartz.RadialEndpoint30NormBatch238
public import Strichartz.RadialAssembly30TimeBatch238
import all Strichartz.RadialAssembly30TimeBatch238

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2380 : CellCertificate := {
  arc := arc019
  norm := norm2380
  time := time2380
  geometry := ⟨(19/40),(173731/250000),(982583/1000000),(417499/500000)⟩
  tangent := ⟨144284,37495,99299⟩
}
theorem cell2380_valid : cell2380.Valid where
  arc := arc019_valid
  norm := norm2380_valid
  time := time2380_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2381 : CellCertificate := {
  arc := arc020
  norm := norm2381
  time := time2381
  geometry := ⟨(12/25),(173731/250000),(982583/1000000),(417499/500000)⟩
  tangent := ⟨144284,37495,99299⟩
}
theorem cell2381_valid : cell2381.Valid where
  arc := arc020_valid
  norm := norm2381_valid
  time := time2381_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2382 : CellCertificate := {
  arc := arc021
  norm := norm2382
  time := time2382
  geometry := ⟨(97/200),(173731/250000),(982583/1000000),(417499/500000)⟩
  tangent := ⟨144284,37495,99299⟩
}
theorem cell2382_valid : cell2382.Valid where
  arc := arc021_valid
  norm := norm2382_valid
  time := time2382_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2383 : CellCertificate := {
  arc := arc022
  norm := norm2383
  time := time2383
  geometry := ⟨(49/100),(173731/250000),(982583/1000000),(417499/500000)⟩
  tangent := ⟨144284,37495,99299⟩
}
theorem cell2383_valid : cell2383.Valid where
  arc := arc022_valid
  norm := norm2383_valid
  time := time2383_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2384 : CellCertificate := {
  arc := arc023
  norm := norm2384
  time := time2384
  geometry := ⟨(99/200),(173731/250000),(982583/1000000),(417499/500000)⟩
  tangent := ⟨144284,37495,99299⟩
}
theorem cell2384_valid : cell2384.Valid where
  arc := arc023_valid
  norm := norm2384_valid
  time := time2384_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2385 : CellCertificate := {
  arc := arc025
  norm := norm2385
  time := time2385
  geometry := ⟨(1/2),(173731/250000),(982583/1000000),(417499/500000)⟩
  tangent := ⟨144284,37495,99299⟩
}
theorem cell2385_valid : cell2385.Valid where
  arc := arc025_valid
  norm := norm2385_valid
  time := time2385_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2386 : CellCertificate := {
  arc := arc027
  norm := norm2386
  time := time2386
  geometry := ⟨(81/160),(36229/50000),(489961/500000),(829367/1000000)⟩
  tangent := ⟨144665,37692,99124⟩
}
theorem cell2386_valid : cell2386.Valid where
  arc := arc027_valid
  norm := norm2386_valid
  time := time2386_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2387 : CellCertificate := {
  arc := arc031
  norm := norm2387
  time := time2387
  geometry := ⟨(41/80),(36229/50000),(489961/500000),(829367/1000000)⟩
  tangent := ⟨144665,37692,99124⟩
}
theorem cell2387_valid : cell2387.Valid where
  arc := arc031_valid
  norm := norm2387_valid
  time := time2387_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2388 : CellCertificate := {
  arc := arc035
  norm := norm2388
  time := time2388
  geometry := ⟨(21/40),(36229/50000),(489961/500000),(829367/1000000)⟩
  tangent := ⟨144665,37692,99124⟩
}
theorem cell2388_valid : cell2388.Valid where
  arc := arc035_valid
  norm := norm2388_valid
  time := time2388_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2389 : CellCertificate := {
  arc := arc039
  norm := norm2389
  time := time2389
  geometry := ⟨(43/80),(36229/50000),(489961/500000),(829367/1000000)⟩
  tangent := ⟨144665,37692,99124⟩
}
theorem cell2389_valid : cell2389.Valid where
  arc := arc039_valid
  norm := norm2389_valid
  time := time2389_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

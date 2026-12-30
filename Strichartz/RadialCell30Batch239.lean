module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch239
import all Strichartz.RadialEndpoint30NormBatch239
public import Strichartz.RadialAssembly30TimeBatch239
import all Strichartz.RadialAssembly30TimeBatch239

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2390 : CellCertificate := {
  arc := arc047
  norm := norm2390
  time := time2390
  geometry := ⟨(11/20),(36229/50000),(489961/500000),(829367/1000000)⟩
  tangent := ⟨144665,37692,99124⟩
}
theorem cell2390_valid : cell2390.Valid where
  arc := arc047_valid
  norm := norm2390_valid
  time := time2390_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2391 : CellCertificate := {
  arc := arc069
  norm := norm2391
  time := time2391
  geometry := ⟨(23/40),(756733/1000000),(976213/1000000),(824897/1000000)⟩
  tangent := ⟨144857,37791,99037⟩
}
theorem cell2391_valid : cell2391.Valid where
  arc := arc069_valid
  norm := norm2391_valid
  time := time2391_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2392 : CellCertificate := {
  arc := arc087
  norm := norm2392
  time := time2392
  geometry := ⟨(3/5),(756733/1000000),(976213/1000000),(824897/1000000)⟩
  tangent := ⟨144857,37791,99037⟩
}
theorem cell2392_valid : cell2392.Valid where
  arc := arc087_valid
  norm := norm2392_valid
  time := time2392_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2393 : CellCertificate := {
  arc := arc095
  norm := norm2393
  time := time2393
  geometry := ⟨(16/25),(401849/500000),(121339/125000),(205391/250000)⟩
  tangent := ⟨145004,37868,98969⟩
}
theorem cell2393_valid : cell2393.Valid where
  arc := arc095_valid
  norm := norm2393_valid
  time := time2393_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2394 : CellCertificate := {
  arc := arc102
  norm := norm2394
  time := time2394
  geometry := ⟨(17/25),(401849/500000),(121339/125000),(205391/250000)⟩
  tangent := ⟨145004,37868,98969⟩
}
theorem cell2394_valid : cell2394.Valid where
  arc := arc102_valid
  norm := norm2394_valid
  time := time2394_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2395 : CellCertificate := {
  arc := arc105
  norm := norm2395
  time := time2395
  geometry := ⟨(4/5),(440257/500000),(192239/200000),(821353/1000000)⟩
  tangent := ⟨145428,38087,98777⟩
}
theorem cell2395_valid : cell2395.Valid where
  arc := arc105_valid
  norm := norm2395_valid
  time := time2395_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2396 : CellCertificate := {
  arc := arc107
  norm := norm2396
  time := time2396
  geometry := ⟨1,(69/100),(473841/500000),(827927/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell2396_valid : cell2396.Valid where
  arc := arc107_valid
  norm := norm2396_valid
  time := time2396_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2397 : CellCertificate := {
  arc := arc000
  norm := norm2397
  time := time2397
  geometry := ⟨(41/400),(531393/1000000),(489437/500000),(857769/1000000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell2397_valid : cell2397.Valid where
  arc := arc000_valid
  norm := norm2397_valid
  time := time2397_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2398 : CellCertificate := {
  arc := arc003
  norm := norm2398
  time := time2398
  geometry := ⟨(41/200),(531393/1000000),(489437/500000),(857769/1000000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell2398_valid : cell2398.Valid where
  arc := arc003_valid
  norm := norm2398_valid
  time := time2398_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2399 : CellCertificate := {
  arc := arc004
  norm := norm2399
  time := time2399
  geometry := ⟨(123/400),(531393/1000000),(489437/500000),(857769/1000000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell2399_valid : cell2399.Valid where
  arc := arc004_valid
  norm := norm2399_valid
  time := time2399_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

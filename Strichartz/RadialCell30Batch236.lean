module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch236
import all Strichartz.RadialEndpoint30NormBatch236
public import Strichartz.RadialAssembly30TimeBatch236
import all Strichartz.RadialAssembly30TimeBatch236

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2360 : CellCertificate := {
  arc := arc087
  norm := norm2360
  time := time2360
  geometry := ⟨(3/5),(189177/250000),(974671/1000000),(414599/500000)⟩
  tangent := ⟨145440,38094,98770⟩
}
theorem cell2360_valid : cell2360.Valid where
  arc := arc087_valid
  norm := norm2360_valid
  time := time2360_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2361 : CellCertificate := {
  arc := arc095
  norm := norm2361
  time := time2361
  geometry := ⟨(16/25),(400587/500000),(969181/1000000),(412931/500000)⟩
  tangent := ⟨145610,38182,98693⟩
}
theorem cell2361_valid : cell2361.Valid where
  arc := arc095_valid
  norm := norm2361_valid
  time := time2361_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2362 : CellCertificate := {
  arc := arc102
  norm := norm2362
  time := time2362
  geometry := ⟨(17/25),(400587/500000),(969181/1000000),(412931/500000)⟩
  tangent := ⟨145610,38182,98693⟩
}
theorem cell2362_valid : cell2362.Valid where
  arc := arc102_valid
  norm := norm2362_valid
  time := time2362_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2363 : CellCertificate := {
  arc := arc105
  norm := norm2363
  time := time2363
  geometry := ⟨(4/5),(875287/1000000),(959641/1000000),(206383/250000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell2363_valid : cell2363.Valid where
  arc := arc105_valid
  norm := norm2363_valid
  time := time2363_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2364 : CellCertificate := {
  arc := arc107
  norm := norm2364
  time := time2364
  geometry := ⟨1,(69/100),(236489/250000),(415961/500000)⟩
  tangent := ⟨146592,38692,98251⟩
}
theorem cell2364_valid : cell2364.Valid where
  arc := arc107_valid
  norm := norm2364_valid
  time := time2364_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2365 : CellCertificate := {
  arc := arc000
  norm := norm2365
  time := time2365
  geometry := ⟨(41/200),(533471/1000000),(976279/1000000),(431231/500000)⟩
  tangent := ⟨139714,35150,101452⟩
}
theorem cell2365_valid : cell2365.Valid where
  arc := arc000_valid
  norm := norm2365_valid
  time := time2365_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2366 : CellCertificate := {
  arc := arc004
  norm := norm2366
  time := time2366
  geometry := ⟨(123/400),(533471/1000000),(976279/1000000),(431231/500000)⟩
  tangent := ⟨139714,35150,101452⟩
}
theorem cell2366_valid : cell2366.Valid where
  arc := arc004_valid
  norm := norm2366_valid
  time := time2366_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2367 : CellCertificate := {
  arc := arc005
  norm := norm2367
  time := time2367
  geometry := ⟨(287/800),(533471/1000000),(976279/1000000),(431231/500000)⟩
  tangent := ⟨139714,35150,101452⟩
}
theorem cell2367_valid : cell2367.Valid where
  arc := arc005_valid
  norm := norm2367_valid
  time := time2367_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2368 : CellCertificate := {
  arc := arc006
  norm := norm2368
  time := time2368
  geometry := ⟨(38437/100000),(533471/1000000),(976279/1000000),(431231/500000)⟩
  tangent := ⟨139714,35150,101452⟩
}
theorem cell2368_valid : cell2368.Valid where
  arc := arc006_valid
  norm := norm2368_valid
  time := time2368_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2369 : CellCertificate := {
  arc := arc007
  norm := norm2369
  time := time2369
  geometry := ⟨(19859/50000),(533471/1000000),(976279/1000000),(431231/500000)⟩
  tangent := ⟨139714,35150,101452⟩
}
theorem cell2369_valid : cell2369.Valid where
  arc := arc007_valid
  norm := norm2369_valid
  time := time2369_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

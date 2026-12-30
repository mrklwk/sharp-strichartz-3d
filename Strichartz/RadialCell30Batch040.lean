module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch040
import all Strichartz.RadialEndpoint30NormBatch040
public import Strichartz.RadialAssembly30TimeBatch040
import all Strichartz.RadialAssembly30TimeBatch040

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0400 : CellCertificate := {
  arc := arc086
  norm := norm0400
  time := time0400
  geometry := ⟨(23/40),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0400_valid : cell0400.Valid where
  arc := arc086_valid
  norm := norm0400_valid
  time := time0400_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0401 : CellCertificate := {
  arc := arc087
  norm := norm0401
  time := time0401
  geometry := ⟨(14453/25000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0401_valid : cell0401.Valid where
  arc := arc087_valid
  norm := norm0401_valid
  time := time0401_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0402 : CellCertificate := {
  arc := arc088
  norm := norm0402
  time := time0402
  geometry := ⟨(93/160),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0402_valid : cell0402.Valid where
  arc := arc088_valid
  norm := norm0402_valid
  time := time0402_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0403 : CellCertificate := {
  arc := arc089
  norm := norm0403
  time := time0403
  geometry := ⟨(58437/100000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0403_valid : cell0403.Valid where
  arc := arc089_valid
  norm := norm0403_valid
  time := time0403_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0404 : CellCertificate := {
  arc := arc090
  norm := norm0404
  time := time0404
  geometry := ⟨(47/80),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0404_valid : cell0404.Valid where
  arc := arc090_valid
  norm := norm0404_valid
  time := time0404_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0405 : CellCertificate := {
  arc := arc091
  norm := norm0405
  time := time0405
  geometry := ⟨(29531/50000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0405_valid : cell0405.Valid where
  arc := arc091_valid
  norm := norm0405_valid
  time := time0405_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0406 : CellCertificate := {
  arc := arc092
  norm := norm0406
  time := time0406
  geometry := ⟨(19/32),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0406_valid : cell0406.Valid where
  arc := arc092_valid
  norm := norm0406_valid
  time := time0406_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0407 : CellCertificate := {
  arc := arc093
  norm := norm0407
  time := time0407
  geometry := ⟨(59687/100000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0407_valid : cell0407.Valid where
  arc := arc093_valid
  norm := norm0407_valid
  time := time0407_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0408 : CellCertificate := {
  arc := arc094
  norm := norm0408
  time := time0408
  geometry := ⟨(3/5),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0408_valid : cell0408.Valid where
  arc := arc094_valid
  norm := norm0408_valid
  time := time0408_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0409 : CellCertificate := {
  arc := arc095
  norm := norm0409
  time := time0409
  geometry := ⟨(241/400),(796573/1000000),(953311/1000000),(841849/1000000)⟩
  tangent := ⟨104905,18935,122188⟩
}
theorem cell0409_valid : cell0409.Valid where
  arc := arc095_valid
  norm := norm0409_valid
  time := time0409_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

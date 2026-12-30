module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch038
import all Strichartz.RadialEndpoint30NormBatch038
public import Strichartz.RadialAssembly30TimeBatch038
import all Strichartz.RadialAssembly30TimeBatch038

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0380 : CellCertificate := {
  arc := arc066
  norm := norm0380
  time := time0380
  geometry := ⟨(687/1250),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0380_valid : cell0380.Valid where
  arc := arc066_valid
  norm := norm0380_valid
  time := time0380_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0381 : CellCertificate := {
  arc := arc067
  norm := norm0381
  time := time0381
  geometry := ⟨(2749/5000),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0381_valid : cell0381.Valid where
  arc := arc067_valid
  norm := norm0381_valid
  time := time0381_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0382 : CellCertificate := {
  arc := arc068
  norm := norm0382
  time := time0382
  geometry := ⟨(11/20),(731589/1000000),(480129/500000),(852553/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0382_valid : cell0382.Valid where
  arc := arc068_valid
  norm := norm0382_valid
  time := time0382_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0383 : CellCertificate := {
  arc := arc069
  norm := norm0383
  time := time0383
  geometry := ⟨(55039/100000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0383_valid : cell0383.Valid where
  arc := arc069_valid
  norm := norm0383_valid
  time := time0383_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0384 : CellCertificate := {
  arc := arc070
  norm := norm0384
  time := time0384
  geometry := ⟨(27539/50000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0384_valid : cell0384.Valid where
  arc := arc070_valid
  norm := norm0384_valid
  time := time0384_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0385 : CellCertificate := {
  arc := arc071
  norm := norm0385
  time := time0385
  geometry := ⟨(55117/100000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0385_valid : cell0385.Valid where
  arc := arc071_valid
  norm := norm0385_valid
  time := time0385_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0386 : CellCertificate := {
  arc := arc072
  norm := norm0386
  time := time0386
  geometry := ⟨(13789/25000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0386_valid : cell0386.Valid where
  arc := arc072_valid
  norm := norm0386_valid
  time := time0386_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0387 : CellCertificate := {
  arc := arc073
  norm := norm0387
  time := time0387
  geometry := ⟨(27617/50000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0387_valid : cell0387.Valid where
  arc := arc073_valid
  norm := norm0387_valid
  time := time0387_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0388 : CellCertificate := {
  arc := arc074
  norm := norm0388
  time := time0388
  geometry := ⟨(3457/6250),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0388_valid : cell0388.Valid where
  arc := arc074_valid
  norm := norm0388_valid
  time := time0388_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0389 : CellCertificate := {
  arc := arc075
  norm := norm0389
  time := time0389
  geometry := ⟨(5539/10000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0389_valid : cell0389.Valid where
  arc := arc075_valid
  norm := norm0389_valid
  time := time0389_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

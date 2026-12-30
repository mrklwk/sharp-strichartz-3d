module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch039
import all Strichartz.RadialEndpoint30NormBatch039
public import Strichartz.RadialAssembly30TimeBatch039
import all Strichartz.RadialAssembly30TimeBatch039

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0390 : CellCertificate := {
  arc := arc076
  norm := norm0390
  time := time0390
  geometry := ⟨(13867/25000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0390_valid : cell0390.Valid where
  arc := arc076_valid
  norm := norm0390_valid
  time := time0390_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0391 : CellCertificate := {
  arc := arc077
  norm := norm0391
  time := time0391
  geometry := ⟨(89/160),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0391_valid : cell0391.Valid where
  arc := arc077_valid
  norm := norm0391_valid
  time := time0391_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0392 : CellCertificate := {
  arc := arc078
  norm := norm0392
  time := time0392
  geometry := ⟨(55781/100000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0392_valid : cell0392.Valid where
  arc := arc078_valid
  norm := norm0392_valid
  time := time0392_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0393 : CellCertificate := {
  arc := arc079
  norm := norm0393
  time := time0393
  geometry := ⟨(55937/100000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0393_valid : cell0393.Valid where
  arc := arc079_valid
  norm := norm0393_valid
  time := time0393_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0394 : CellCertificate := {
  arc := arc080
  norm := norm0394
  time := time0394
  geometry := ⟨(56093/100000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0394_valid : cell0394.Valid where
  arc := arc080_valid
  norm := norm0394_valid
  time := time0394_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0395 : CellCertificate := {
  arc := arc081
  norm := norm0395
  time := time0395
  geometry := ⟨(9/16),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0395_valid : cell0395.Valid where
  arc := arc081_valid
  norm := norm0395_valid
  time := time0395_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0396 : CellCertificate := {
  arc := arc082
  norm := norm0396
  time := time0396
  geometry := ⟨(28203/50000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0396_valid : cell0396.Valid where
  arc := arc082_valid
  norm := norm0396_valid
  time := time0396_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0397 : CellCertificate := {
  arc := arc083
  norm := norm0397
  time := time0397
  geometry := ⟨(28281/50000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0397_valid : cell0397.Valid where
  arc := arc083_valid
  norm := norm0397_valid
  time := time0397_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0398 : CellCertificate := {
  arc := arc084
  norm := norm0398
  time := time0398
  geometry := ⟨(91/160),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0398_valid : cell0398.Valid where
  arc := arc084_valid
  norm := norm0398_valid
  time := time0398_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0399 : CellCertificate := {
  arc := arc085
  norm := norm0399
  time := time0399
  geometry := ⟨(57187/100000),(30609/40000),(239473/250000),(846419/1000000)⟩
  tangent := ⟨104879,18924,122208⟩
}
theorem cell0399_valid : cell0399.Valid where
  arc := arc085_valid
  norm := norm0399_valid
  time := time0399_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

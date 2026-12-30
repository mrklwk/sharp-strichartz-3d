module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch033
import all Strichartz.RadialEndpoint30NormBatch033
public import Strichartz.RadialAssembly30TimeBatch033
import all Strichartz.RadialAssembly30TimeBatch033

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0330 : CellCertificate := {
  arc := arc000
  norm := norm0330
  time := time0330
  geometry := ⟨(41/100),(293597/500000),(911569/1000000),(216897/250000)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0330_valid : cell0330.Valid where
  arc := arc000_valid
  norm := norm0330_valid
  time := time0330_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0331 : CellCertificate := {
  arc := arc009
  norm := norm0331
  time := time0331
  geometry := ⟨(87/200),(553233/1000000),(475681/500000),(175133/200000)⟩
  tangent := ⟨104646,18829,122377⟩
}
theorem cell0331_valid : cell0331.Valid where
  arc := arc009_valid
  norm := norm0331_valid
  time := time0331_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0332 : CellCertificate := {
  arc := arc012
  norm := norm0332
  time := time0332
  geometry := ⟨(179/400),(553233/1000000),(475681/500000),(175133/200000)⟩
  tangent := ⟨104646,18829,122377⟩
}
theorem cell0332_valid : cell0332.Valid where
  arc := arc012_valid
  norm := norm0332_valid
  time := time0332_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0333 : CellCertificate := {
  arc := arc014
  norm := norm0333
  time := time0333
  geometry := ⟨(23/50),(553233/1000000),(475681/500000),(175133/200000)⟩
  tangent := ⟨104646,18829,122377⟩
}
theorem cell0333_valid : cell0333.Valid where
  arc := arc014_valid
  norm := norm0333_valid
  time := time0333_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0334 : CellCertificate := {
  arc := arc017
  norm := norm0334
  time := time0334
  geometry := ⟨(47/100),(20889/31250),(14997/15625),(172497/200000)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0334_valid : cell0334.Valid where
  arc := arc017_valid
  norm := norm0334_valid
  time := time0334_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0335 : CellCertificate := {
  arc := arc019
  norm := norm0335
  time := time0335
  geometry := ⟨(12/25),(20889/31250),(14997/15625),(172497/200000)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0335_valid : cell0335.Valid where
  arc := arc019_valid
  norm := norm0335_valid
  time := time0335_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0336 : CellCertificate := {
  arc := arc021
  norm := norm0336
  time := time0336
  geometry := ⟨(97/200),(20889/31250),(14997/15625),(172497/200000)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0336_valid : cell0336.Valid where
  arc := arc021_valid
  norm := norm0336_valid
  time := time0336_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0337 : CellCertificate := {
  arc := arc022
  norm := norm0337
  time := time0337
  geometry := ⟨(49/100),(20889/31250),(14997/15625),(172497/200000)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0337_valid : cell0337.Valid where
  arc := arc022_valid
  norm := norm0337_valid
  time := time0337_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0338 : CellCertificate := {
  arc := arc023
  norm := norm0338
  time := time0338
  geometry := ⟨(99/200),(20889/31250),(14997/15625),(172497/200000)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0338_valid : cell0338.Valid where
  arc := arc023_valid
  norm := norm0338_valid
  time := time0338_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0339 : CellCertificate := {
  arc := arc025
  norm := norm0339
  time := time0339
  geometry := ⟨(199/400),(20889/31250),(14997/15625),(172497/200000)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0339_valid : cell0339.Valid where
  arc := arc025_valid
  norm := norm0339_valid
  time := time0339_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

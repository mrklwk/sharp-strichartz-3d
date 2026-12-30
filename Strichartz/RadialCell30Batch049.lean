module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch049
import all Strichartz.RadialEndpoint30NormBatch049
public import Strichartz.RadialAssembly30TimeBatch049
import all Strichartz.RadialAssembly30TimeBatch049

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0490 : CellCertificate := {
  arc := arc106
  norm := norm0490
  time := time0490
  geometry := ⟨(4/5),(52829/62500),(188879/200000),(105077/125000)⟩
  tangent := ⟨106509,19601,121018⟩
}
theorem cell0490_valid : cell0490.Valid where
  arc := arc106_valid
  norm := norm0490_valid
  time := time0490_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0491 : CellCertificate := {
  arc := arc107
  norm := norm0491
  time := time0491
  geometry := ⟨1,(69/100),(930301/1000000),(844937/1000000)⟩
  tangent := ⟨106481,19589,121039⟩
}
theorem cell0491_valid : cell0491.Valid where
  arc := arc107_valid
  norm := norm0491_valid
  time := time0491_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0492 : CellCertificate := {
  arc := arc000
  norm := norm0492
  time := time0492
  geometry := ⟨(41/100),(114533/200000),(57117/62500),(43291/50000)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0492_valid : cell0492.Valid where
  arc := arc000_valid
  norm := norm0492_valid
  time := time0492_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0493 : CellCertificate := {
  arc := arc009
  norm := norm0493
  time := time0493
  geometry := ⟨(87/200),(68511/125000),(38211/40000),(872253/1000000)⟩
  tangent := ⟨106352,19536,121130⟩
}
theorem cell0493_valid : cell0493.Valid where
  arc := arc009_valid
  norm := norm0493_valid
  time := time0493_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0494 : CellCertificate := {
  arc := arc012
  norm := norm0494
  time := time0494
  geometry := ⟨(179/400),(68511/125000),(38211/40000),(872253/1000000)⟩
  tangent := ⟨106352,19536,121130⟩
}
theorem cell0494_valid : cell0494.Valid where
  arc := arc012_valid
  norm := norm0494_valid
  time := time0494_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0495 : CellCertificate := {
  arc := arc014
  norm := norm0495
  time := time0495
  geometry := ⟨(23/50),(68511/125000),(38211/40000),(872253/1000000)⟩
  tangent := ⟨106352,19536,121130⟩
}
theorem cell0495_valid : cell0495.Valid where
  arc := arc014_valid
  norm := norm0495_valid
  time := time0495_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0496 : CellCertificate := {
  arc := arc017
  norm := norm0496
  time := time0496
  geometry := ⟨(47/100),(66957/100000),(95989/100000),(86393/100000)⟩
  tangent := ⟨109833,21011,118672⟩
}
theorem cell0496_valid : cell0496.Valid where
  arc := arc017_valid
  norm := norm0496_valid
  time := time0496_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0497 : CellCertificate := {
  arc := arc019
  norm := norm0497
  time := time0497
  geometry := ⟨(12/25),(66957/100000),(95989/100000),(86393/100000)⟩
  tangent := ⟨109833,21011,118672⟩
}
theorem cell0497_valid : cell0497.Valid where
  arc := arc019_valid
  norm := norm0497_valid
  time := time0497_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0498 : CellCertificate := {
  arc := arc021
  norm := norm0498
  time := time0498
  geometry := ⟨(97/200),(66957/100000),(95989/100000),(86393/100000)⟩
  tangent := ⟨109833,21011,118672⟩
}
theorem cell0498_valid : cell0498.Valid where
  arc := arc021_valid
  norm := norm0498_valid
  time := time0498_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0499 : CellCertificate := {
  arc := arc022
  norm := norm0499
  time := time0499
  geometry := ⟨(49/100),(66957/100000),(95989/100000),(86393/100000)⟩
  tangent := ⟨109833,21011,118672⟩
}
theorem cell0499_valid : cell0499.Valid where
  arc := arc022_valid
  norm := norm0499_valid
  time := time0499_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

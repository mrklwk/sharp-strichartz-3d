module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch048
import all Strichartz.RadialEndpoint30NormBatch048
public import Strichartz.RadialAssembly30TimeBatch048
import all Strichartz.RadialAssembly30TimeBatch048

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0480 : CellCertificate := {
  arc := arc093
  norm := norm0480
  time := time0480
  geometry := ⟨(59687/100000),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0480_valid : cell0480.Valid where
  arc := arc093_valid
  norm := norm0480_valid
  time := time0480_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0481 : CellCertificate := {
  arc := arc094
  norm := norm0481
  time := time0481
  geometry := ⟨(3/5),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0481_valid : cell0481.Valid where
  arc := arc094_valid
  norm := norm0481_valid
  time := time0481_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0482 : CellCertificate := {
  arc := arc095
  norm := norm0482
  time := time0482
  geometry := ⟨(121/200),(798087/1000000),(476633/500000),(52671/62500)⟩
  tangent := ⟨106529,19609,121005⟩
}
theorem cell0482_valid : cell0482.Valid where
  arc := arc095_valid
  norm := norm0482_valid
  time := time0482_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0483 : CellCertificate := {
  arc := arc097
  norm := norm0483
  time := time0483
  geometry := ⟨(61/100),(798087/1000000),(476633/500000),(52671/62500)⟩
  tangent := ⟨106529,19609,121005⟩
}
theorem cell0483_valid : cell0483.Valid where
  arc := arc097_valid
  norm := norm0483_valid
  time := time0483_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0484 : CellCertificate := {
  arc := arc098
  norm := norm0484
  time := time0484
  geometry := ⟨(31/50),(798087/1000000),(476633/500000),(52671/62500)⟩
  tangent := ⟨106529,19609,121005⟩
}
theorem cell0484_valid : cell0484.Valid where
  arc := arc098_valid
  norm := norm0484_valid
  time := time0484_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0485 : CellCertificate := {
  arc := arc100
  norm := norm0485
  time := time0485
  geometry := ⟨(63/100),(798087/1000000),(476633/500000),(52671/62500)⟩
  tangent := ⟨106529,19609,121005⟩
}
theorem cell0485_valid : cell0485.Valid where
  arc := arc100_valid
  norm := norm0485_valid
  time := time0485_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0486 : CellCertificate := {
  arc := arc101
  norm := norm0486
  time := time0486
  geometry := ⟨(16/25),(798087/1000000),(476633/500000),(52671/62500)⟩
  tangent := ⟨106529,19609,121005⟩
}
theorem cell0486_valid : cell0486.Valid where
  arc := arc101_valid
  norm := norm0486_valid
  time := time0486_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0487 : CellCertificate := {
  arc := arc102
  norm := norm0487
  time := time0487
  geometry := ⟨(33/50),(798087/1000000),(476633/500000),(52671/62500)⟩
  tangent := ⟨106529,19609,121005⟩
}
theorem cell0487_valid : cell0487.Valid where
  arc := arc102_valid
  norm := norm0487_valid
  time := time0487_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0488 : CellCertificate := {
  arc := arc104
  norm := norm0488
  time := time0488
  geometry := ⟨(17/25),(798087/1000000),(476633/500000),(52671/62500)⟩
  tangent := ⟨106529,19609,121005⟩
}
theorem cell0488_valid : cell0488.Valid where
  arc := arc104_valid
  norm := norm0488_valid
  time := time0488_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0489 : CellCertificate := {
  arc := arc105
  norm := norm0489
  time := time0489
  geometry := ⟨(37/50),(52829/62500),(188879/200000),(105077/125000)⟩
  tangent := ⟨106509,19601,121018⟩
}
theorem cell0489_valid : cell0489.Valid where
  arc := arc105_valid
  norm := norm0489_valid
  time := time0489_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch248
import all Strichartz.RadialEndpoint30NormBatch248
public import Strichartz.RadialAssembly30TimeBatch248
import all Strichartz.RadialAssembly30TimeBatch248

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2480 : CellCertificate := {
  arc := arc004
  norm := norm2480
  time := time2480
  geometry := ⟨(123/400),(1657/3125),(984901/1000000),(422531/500000)⟩
  tangent := ⟨139147,34864,101723⟩
}
theorem cell2480_valid : cell2480.Valid where
  arc := arc004_valid
  norm := norm2480_valid
  time := time2480_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2481 : CellCertificate := {
  arc := arc005
  norm := norm2481
  time := time2481
  geometry := ⟨(287/800),(1657/3125),(984901/1000000),(422531/500000)⟩
  tangent := ⟨139147,34864,101723⟩
}
theorem cell2481_valid : cell2481.Valid where
  arc := arc005_valid
  norm := norm2481_valid
  time := time2481_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2482 : CellCertificate := {
  arc := arc006
  norm := norm2482
  time := time2482
  geometry := ⟨(38437/100000),(1657/3125),(984901/1000000),(422531/500000)⟩
  tangent := ⟨139147,34864,101723⟩
}
theorem cell2482_valid : cell2482.Valid where
  arc := arc006_valid
  norm := norm2482_valid
  time := time2482_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2483 : CellCertificate := {
  arc := arc007
  norm := norm2483
  time := time2483
  geometry := ⟨(19859/50000),(1657/3125),(984901/1000000),(422531/500000)⟩
  tangent := ⟨139147,34864,101723⟩
}
theorem cell2483_valid : cell2483.Valid where
  arc := arc007_valid
  norm := norm2483_valid
  time := time2483_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2484 : CellCertificate := {
  arc := arc008
  norm := norm2484
  time := time2484
  geometry := ⟨(41/100),(1657/3125),(984901/1000000),(422531/500000)⟩
  tangent := ⟨139147,34864,101723⟩
}
theorem cell2484_valid : cell2484.Valid where
  arc := arc008_valid
  norm := norm2484_valid
  time := time2484_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2485 : CellCertificate := {
  arc := arc009
  norm := norm2485
  time := time2485
  geometry := ⟨(169/400),(644421/1000000),(494861/500000),(827141/1000000)⟩
  tangent := ⟨141778,36204,100468⟩
}
theorem cell2485_valid : cell2485.Valid where
  arc := arc009_valid
  norm := norm2485_valid
  time := time2485_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2486 : CellCertificate := {
  arc := arc010
  norm := norm2486
  time := time2486
  geometry := ⟨(87/200),(644421/1000000),(494861/500000),(827141/1000000)⟩
  tangent := ⟨141778,36204,100468⟩
}
theorem cell2486_valid : cell2486.Valid where
  arc := arc010_valid
  norm := norm2486_valid
  time := time2486_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2487 : CellCertificate := {
  arc := arc012
  norm := norm2487
  time := time2487
  geometry := ⟨(179/400),(644421/1000000),(494861/500000),(827141/1000000)⟩
  tangent := ⟨141778,36204,100468⟩
}
theorem cell2487_valid : cell2487.Valid where
  arc := arc012_valid
  norm := norm2487_valid
  time := time2487_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2488 : CellCertificate := {
  arc := arc014
  norm := norm2488
  time := time2488
  geometry := ⟨(23/50),(644421/1000000),(494861/500000),(827141/1000000)⟩
  tangent := ⟨141778,36204,100468⟩
}
theorem cell2488_valid : cell2488.Valid where
  arc := arc014_valid
  norm := norm2488_valid
  time := time2488_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2489 : CellCertificate := {
  arc := arc017
  norm := norm2489
  time := time2489
  geometry := ⟨(47/100),(688879/1000000),(123523/125000),(204831/250000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell2489_valid : cell2489.Valid where
  arc := arc017_valid
  norm := norm2489_valid
  time := time2489_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

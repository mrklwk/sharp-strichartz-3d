module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch243
import all Strichartz.RadialEndpoint30NormBatch243
public import Strichartz.RadialAssembly30TimeBatch243
import all Strichartz.RadialAssembly30TimeBatch243

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2430 : CellCertificate := {
  arc := arc005
  norm := norm2430
  time := time2430
  geometry := ⟨(287/800),(265281/500000),(196273/200000),(213143/250000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell2430_valid : cell2430.Valid where
  arc := arc005_valid
  norm := norm2430_valid
  time := time2430_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2431 : CellCertificate := {
  arc := arc006
  norm := norm2431
  time := time2431
  geometry := ⟨(38437/100000),(265281/500000),(196273/200000),(213143/250000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell2431_valid : cell2431.Valid where
  arc := arc006_valid
  norm := norm2431_valid
  time := time2431_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2432 : CellCertificate := {
  arc := arc007
  norm := norm2432
  time := time2432
  geometry := ⟨(19859/50000),(265281/500000),(196273/200000),(213143/250000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell2432_valid : cell2432.Valid where
  arc := arc007_valid
  norm := norm2432_valid
  time := time2432_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2433 : CellCertificate := {
  arc := arc008
  norm := norm2433
  time := time2433
  geometry := ⟨(41/100),(265281/500000),(196273/200000),(213143/250000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell2433_valid : cell2433.Valid where
  arc := arc008_valid
  norm := norm2433_valid
  time := time2433_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2434 : CellCertificate := {
  arc := arc009
  norm := norm2434
  time := time2434
  geometry := ⟨(169/400),(80769/125000),(493617/500000),(834003/1000000)⟩
  tangent := ⟨141803,36217,100455⟩
}
theorem cell2434_valid : cell2434.Valid where
  arc := arc009_valid
  norm := norm2434_valid
  time := time2434_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2435 : CellCertificate := {
  arc := arc010
  norm := norm2435
  time := time2435
  geometry := ⟨(87/200),(80769/125000),(493617/500000),(834003/1000000)⟩
  tangent := ⟨141803,36217,100455⟩
}
theorem cell2435_valid : cell2435.Valid where
  arc := arc010_valid
  norm := norm2435_valid
  time := time2435_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2436 : CellCertificate := {
  arc := arc012
  norm := norm2436
  time := time2436
  geometry := ⟨(353/800),(80769/125000),(493617/500000),(834003/1000000)⟩
  tangent := ⟨141803,36217,100455⟩
}
theorem cell2436_valid : cell2436.Valid where
  arc := arc012_valid
  norm := norm2436_valid
  time := time2436_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2437 : CellCertificate := {
  arc := arc013
  norm := norm2437
  time := time2437
  geometry := ⟨(179/400),(80769/125000),(493617/500000),(834003/1000000)⟩
  tangent := ⟨141803,36217,100455⟩
}
theorem cell2437_valid : cell2437.Valid where
  arc := arc013_valid
  norm := norm2437_valid
  time := time2437_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2438 : CellCertificate := {
  arc := arc014
  norm := norm2438
  time := time2438
  geometry := ⟨(363/800),(80769/125000),(493617/500000),(834003/1000000)⟩
  tangent := ⟨141803,36217,100455⟩
}
theorem cell2438_valid : cell2438.Valid where
  arc := arc014_valid
  norm := norm2438_valid
  time := time2438_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2439 : CellCertificate := {
  arc := arc015
  norm := norm2439
  time := time2439
  geometry := ⟨(23/50),(80769/125000),(493617/500000),(834003/1000000)⟩
  tangent := ⟨141803,36217,100455⟩
}
theorem cell2439_valid : cell2439.Valid where
  arc := arc015_valid
  norm := norm2439_valid
  time := time2439_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

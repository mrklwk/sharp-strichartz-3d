module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch245
import all Strichartz.RadialEndpoint30NormBatch245
public import Strichartz.RadialAssembly30TimeBatch245
import all Strichartz.RadialAssembly30TimeBatch245

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2450 : CellCertificate := {
  arc := arc095
  norm := norm2450
  time := time2450
  geometry := ⟨(17/25),(812273/1000000),(97369/100000),(101591/125000)⟩
  tangent := ⟨143746,37217,99547⟩
}
theorem cell2450_valid : cell2450.Valid where
  arc := arc095_valid
  norm := norm2450_valid
  time := time2450_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2451 : CellCertificate := {
  arc := arc105
  norm := norm2451
  time := time2451
  geometry := ⟨(4/5),(445969/500000),(964217/1000000),(812907/1000000)⟩
  tangent := ⟨144274,37490,99303⟩
}
theorem cell2451_valid : cell2451.Valid where
  arc := arc105_valid
  norm := norm2451_valid
  time := time2451_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2452 : CellCertificate := {
  arc := arc107
  norm := norm2452
  time := time2452
  geometry := ⟨1,(69/100),(475497/500000),(163963/200000)⟩
  tangent := ⟨144857,37791,99037⟩
}
theorem cell2452_valid : cell2452.Valid where
  arc := arc107_valid
  norm := norm2452_valid
  time := time2452_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2453 : CellCertificate := {
  arc := arc000
  norm := norm2453
  time := time2453
  geometry := ⟨(41/400),(106077/200000),(983721/1000000),(847621/1000000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell2453_valid : cell2453.Valid where
  arc := arc000_valid
  norm := norm2453_valid
  time := time2453_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2454 : CellCertificate := {
  arc := arc003
  norm := norm2454
  time := time2454
  geometry := ⟨(41/200),(106077/200000),(983721/1000000),(847621/1000000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell2454_valid : cell2454.Valid where
  arc := arc003_valid
  norm := norm2454_valid
  time := time2454_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2455 : CellCertificate := {
  arc := arc004
  norm := norm2455
  time := time2455
  geometry := ⟨(123/400),(106077/200000),(983721/1000000),(847621/1000000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell2455_valid : cell2455.Valid where
  arc := arc004_valid
  norm := norm2455_valid
  time := time2455_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2456 : CellCertificate := {
  arc := arc005
  norm := norm2456
  time := time2456
  geometry := ⟨(287/800),(106077/200000),(983721/1000000),(847621/1000000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell2456_valid : cell2456.Valid where
  arc := arc005_valid
  norm := norm2456_valid
  time := time2456_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2457 : CellCertificate := {
  arc := arc006
  norm := norm2457
  time := time2457
  geometry := ⟨(38437/100000),(106077/200000),(983721/1000000),(847621/1000000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell2457_valid : cell2457.Valid where
  arc := arc006_valid
  norm := norm2457_valid
  time := time2457_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2458 : CellCertificate := {
  arc := arc007
  norm := norm2458
  time := time2458
  geometry := ⟨(19859/50000),(106077/200000),(983721/1000000),(847621/1000000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell2458_valid : cell2458.Valid where
  arc := arc007_valid
  norm := norm2458_valid
  time := time2458_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2459 : CellCertificate := {
  arc := arc008
  norm := norm2459
  time := time2459
  geometry := ⟨(41/100),(106077/200000),(983721/1000000),(847621/1000000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell2459_valid : cell2459.Valid where
  arc := arc008_valid
  norm := norm2459_valid
  time := time2459_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

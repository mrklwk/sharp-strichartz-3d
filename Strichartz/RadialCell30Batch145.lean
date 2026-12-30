module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch145
import all Strichartz.RadialEndpoint30NormBatch145
public import Strichartz.RadialAssembly30TimeBatch145
import all Strichartz.RadialAssembly30TimeBatch145

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1450 : CellCertificate := {
  arc := arc043
  norm := norm1450
  time := time1450
  geometry := ⟨(43/80),(23641/31250),(954689/1000000),(13648/15625)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1450_valid : cell1450.Valid where
  arc := arc043_valid
  norm := norm1450_valid
  time := time1450_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1451 : CellCertificate := {
  arc := arc047
  norm := norm1451
  time := time1451
  geometry := ⟨(87/160),(23641/31250),(954689/1000000),(13648/15625)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1451_valid : cell1451.Valid where
  arc := arc047_valid
  norm := norm1451_valid
  time := time1451_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1452 : CellCertificate := {
  arc := arc053
  norm := norm1452
  time := time1452
  geometry := ⟨(11/20),(23641/31250),(954689/1000000),(13648/15625)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1452_valid : cell1452.Valid where
  arc := arc053_valid
  norm := norm1452_valid
  time := time1452_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1453 : CellCertificate := {
  arc := arc069
  norm := norm1453
  time := time1453
  geometry := ⟨(89/160),(156029/200000),(951647/1000000),(868497/1000000)⟩
  tangent := ⟨135638,33093,103462⟩
}
theorem cell1453_valid : cell1453.Valid where
  arc := arc069_valid
  norm := norm1453_valid
  time := time1453_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1454 : CellCertificate := {
  arc := arc078
  norm := norm1454
  time := time1454
  geometry := ⟨(9/16),(156029/200000),(951647/1000000),(868497/1000000)⟩
  tangent := ⟨135638,33093,103462⟩
}
theorem cell1454_valid : cell1454.Valid where
  arc := arc078_valid
  norm := norm1454_valid
  time := time1454_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1455 : CellCertificate := {
  arc := arc082
  norm := norm1455
  time := time1455
  geometry := ⟨(23/40),(156029/200000),(951647/1000000),(868497/1000000)⟩
  tangent := ⟨135638,33093,103462⟩
}
theorem cell1455_valid : cell1455.Valid where
  arc := arc082_valid
  norm := norm1455_valid
  time := time1455_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1456 : CellCertificate := {
  arc := arc087
  norm := norm1456
  time := time1456
  geometry := ⟨(47/80),(156029/200000),(951647/1000000),(868497/1000000)⟩
  tangent := ⟨135638,33093,103462⟩
}
theorem cell1456_valid : cell1456.Valid where
  arc := arc087_valid
  norm := norm1456_valid
  time := time1456_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1457 : CellCertificate := {
  arc := arc091
  norm := norm1457
  time := time1457
  geometry := ⟨(3/5),(156029/200000),(951647/1000000),(868497/1000000)⟩
  tangent := ⟨135638,33093,103462⟩
}
theorem cell1457_valid : cell1457.Valid where
  arc := arc091_valid
  norm := norm1457_valid
  time := time1457_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1458 : CellCertificate := {
  arc := arc095
  norm := norm1458
  time := time1458
  geometry := ⟨(31/50),(403749/500000),(946417/1000000),(216163/250000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1458_valid : cell1458.Valid where
  arc := arc095_valid
  norm := norm1458_valid
  time := time1458_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1459 : CellCertificate := {
  arc := arc100
  norm := norm1459
  time := time1459
  geometry := ⟨(16/25),(403749/500000),(946417/1000000),(216163/250000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1459_valid : cell1459.Valid where
  arc := arc100_valid
  norm := norm1459_valid
  time := time1459_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

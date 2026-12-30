module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch175
import all Strichartz.RadialEndpoint30NormBatch175
public import Strichartz.RadialAssembly30TimeBatch175
import all Strichartz.RadialAssembly30TimeBatch175

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1750 : CellCertificate := {
  arc := arc023
  norm := norm1750
  time := time1750
  geometry := ⟨(99/200),(145841/200000),(239657/250000),(884153/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell1750_valid : cell1750.Valid where
  arc := arc023_valid
  norm := norm1750_valid
  time := time1750_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1751 : CellCertificate := {
  arc := arc025
  norm := norm1751
  time := time1751
  geometry := ⟨(1/2),(145841/200000),(239657/250000),(884153/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell1751_valid : cell1751.Valid where
  arc := arc025_valid
  norm := norm1751_valid
  time := time1751_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1752 : CellCertificate := {
  arc := arc027
  norm := norm1752
  time := time1752
  geometry := ⟨(81/160),(767749/1000000),(954441/1000000),(176897/200000)⟩
  tangent := ⟨148325,39596,97482⟩
}
theorem cell1752_valid : cell1752.Valid where
  arc := arc027_valid
  norm := norm1752_valid
  time := time1752_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1753 : CellCertificate := {
  arc := arc031
  norm := norm1753
  time := time1753
  geometry := ⟨(41/80),(767749/1000000),(954441/1000000),(176897/200000)⟩
  tangent := ⟨148325,39596,97482⟩
}
theorem cell1753_valid : cell1753.Valid where
  arc := arc031_valid
  norm := norm1753_valid
  time := time1753_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1754 : CellCertificate := {
  arc := arc035
  norm := norm1754
  time := time1754
  geometry := ⟨(83/160),(767749/1000000),(954441/1000000),(176897/200000)⟩
  tangent := ⟨148325,39596,97482⟩
}
theorem cell1754_valid : cell1754.Valid where
  arc := arc035_valid
  norm := norm1754_valid
  time := time1754_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1755 : CellCertificate := {
  arc := arc037
  norm := norm1755
  time := time1755
  geometry := ⟨(21/40),(767749/1000000),(954441/1000000),(176897/200000)⟩
  tangent := ⟨148325,39596,97482⟩
}
theorem cell1755_valid : cell1755.Valid where
  arc := arc037_valid
  norm := norm1755_valid
  time := time1755_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1756 : CellCertificate := {
  arc := arc039
  norm := norm1756
  time := time1756
  geometry := ⟨(17/32),(767749/1000000),(954441/1000000),(176897/200000)⟩
  tangent := ⟨148325,39596,97482⟩
}
theorem cell1756_valid : cell1756.Valid where
  arc := arc039_valid
  norm := norm1756_valid
  time := time1756_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1757 : CellCertificate := {
  arc := arc043
  norm := norm1757
  time := time1757
  geometry := ⟨(43/80),(767749/1000000),(954441/1000000),(176897/200000)⟩
  tangent := ⟨148325,39596,97482⟩
}
theorem cell1757_valid : cell1757.Valid where
  arc := arc043_valid
  norm := norm1757_valid
  time := time1757_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1758 : CellCertificate := {
  arc := arc047
  norm := norm1758
  time := time1758
  geometry := ⟨(87/160),(767749/1000000),(954441/1000000),(176897/200000)⟩
  tangent := ⟨148325,39596,97482⟩
}
theorem cell1758_valid : cell1758.Valid where
  arc := arc047_valid
  norm := norm1758_valid
  time := time1758_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1759 : CellCertificate := {
  arc := arc053
  norm := norm1759
  time := time1759
  geometry := ⟨(54687/100000),(767749/1000000),(954441/1000000),(176897/200000)⟩
  tangent := ⟨148325,39596,97482⟩
}
theorem cell1759_valid : cell1759.Valid where
  arc := arc053_valid
  norm := norm1759_valid
  time := time1759_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

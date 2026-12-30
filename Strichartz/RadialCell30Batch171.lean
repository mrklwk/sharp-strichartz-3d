module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch171
import all Strichartz.RadialEndpoint30NormBatch171
public import Strichartz.RadialAssembly30TimeBatch171
import all Strichartz.RadialAssembly30TimeBatch171

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1710 : CellCertificate := {
  arc := arc009
  norm := norm1710
  time := time1710
  geometry := ⟨(87/200),(160439/250000),(120261/125000),(880099/1000000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell1710_valid : cell1710.Valid where
  arc := arc009_valid
  norm := norm1710_valid
  time := time1710_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1711 : CellCertificate := {
  arc := arc012
  norm := norm1711
  time := time1711
  geometry := ⟨(179/400),(160439/250000),(120261/125000),(880099/1000000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell1711_valid : cell1711.Valid where
  arc := arc012_valid
  norm := norm1711_valid
  time := time1711_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1712 : CellCertificate := {
  arc := arc014
  norm := norm1712
  time := time1712
  geometry := ⟨(23/50),(160439/250000),(120261/125000),(880099/1000000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell1712_valid : cell1712.Valid where
  arc := arc014_valid
  norm := norm1712_valid
  time := time1712_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1713 : CellCertificate := {
  arc := arc017
  norm := norm1713
  time := time1713
  geometry := ⟨(47/100),(363981/500000),(958579/1000000),(883199/1000000)⟩
  tangent := ⟨144852,37789,99038⟩
}
theorem cell1713_valid : cell1713.Valid where
  arc := arc017_valid
  norm := norm1713_valid
  time := time1713_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1714 : CellCertificate := {
  arc := arc019
  norm := norm1714
  time := time1714
  geometry := ⟨(12/25),(363981/500000),(958579/1000000),(883199/1000000)⟩
  tangent := ⟨144852,37789,99038⟩
}
theorem cell1714_valid : cell1714.Valid where
  arc := arc019_valid
  norm := norm1714_valid
  time := time1714_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1715 : CellCertificate := {
  arc := arc021
  norm := norm1715
  time := time1715
  geometry := ⟨(97/200),(363981/500000),(958579/1000000),(883199/1000000)⟩
  tangent := ⟨144852,37789,99038⟩
}
theorem cell1715_valid : cell1715.Valid where
  arc := arc021_valid
  norm := norm1715_valid
  time := time1715_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1716 : CellCertificate := {
  arc := arc022
  norm := norm1716
  time := time1716
  geometry := ⟨(49/100),(363981/500000),(958579/1000000),(883199/1000000)⟩
  tangent := ⟨144852,37789,99038⟩
}
theorem cell1716_valid : cell1716.Valid where
  arc := arc022_valid
  norm := norm1716_valid
  time := time1716_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1717 : CellCertificate := {
  arc := arc023
  norm := norm1717
  time := time1717
  geometry := ⟨(99/200),(363981/500000),(958579/1000000),(883199/1000000)⟩
  tangent := ⟨144852,37789,99038⟩
}
theorem cell1717_valid : cell1717.Valid where
  arc := arc023_valid
  norm := norm1717_valid
  time := time1717_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1718 : CellCertificate := {
  arc := arc025
  norm := norm1718
  time := time1718
  geometry := ⟨(1/2),(363981/500000),(958579/1000000),(883199/1000000)⟩
  tangent := ⟨144852,37789,99038⟩
}
theorem cell1718_valid : cell1718.Valid where
  arc := arc025_valid
  norm := norm1718_valid
  time := time1718_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1719 : CellCertificate := {
  arc := arc027
  norm := norm1719
  time := time1719
  geometry := ⟨(81/160),(191709/250000),(954403/1000000),(883601/1000000)⟩
  tangent := ⟨147170,38993,97993⟩
}
theorem cell1719_valid : cell1719.Valid where
  arc := arc027_valid
  norm := norm1719_valid
  time := time1719_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

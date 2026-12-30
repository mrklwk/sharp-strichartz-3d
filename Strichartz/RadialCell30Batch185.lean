module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch185
import all Strichartz.RadialEndpoint30NormBatch185
public import Strichartz.RadialAssembly30TimeBatch185
import all Strichartz.RadialAssembly30TimeBatch185

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1850 : CellCertificate := {
  arc := arc017
  norm := norm1850
  time := time1850
  geometry := ⟨(93/200),(183001/250000),(479599/500000),(177213/200000)⟩
  tangent := ⟨148942,39919,97211⟩
}
theorem cell1850_valid : cell1850.Valid where
  arc := arc017_valid
  norm := norm1850_valid
  time := time1850_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1851 : CellCertificate := {
  arc := arc018
  norm := norm1851
  time := time1851
  geometry := ⟨(47/100),(183001/250000),(479599/500000),(177213/200000)⟩
  tangent := ⟨148942,39919,97211⟩
}
theorem cell1851_valid : cell1851.Valid where
  arc := arc018_valid
  norm := norm1851_valid
  time := time1851_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1852 : CellCertificate := {
  arc := arc019
  norm := norm1852
  time := time1852
  geometry := ⟨(19/40),(183001/250000),(479599/500000),(177213/200000)⟩
  tangent := ⟨148942,39919,97211⟩
}
theorem cell1852_valid : cell1852.Valid where
  arc := arc019_valid
  norm := norm1852_valid
  time := time1852_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1853 : CellCertificate := {
  arc := arc020
  norm := norm1853
  time := time1853
  geometry := ⟨(12/25),(183001/250000),(479599/500000),(177213/200000)⟩
  tangent := ⟨148942,39919,97211⟩
}
theorem cell1853_valid : cell1853.Valid where
  arc := arc020_valid
  norm := norm1853_valid
  time := time1853_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1854 : CellCertificate := {
  arc := arc021
  norm := norm1854
  time := time1854
  geometry := ⟨(97/200),(183001/250000),(479599/500000),(177213/200000)⟩
  tangent := ⟨148942,39919,97211⟩
}
theorem cell1854_valid : cell1854.Valid where
  arc := arc021_valid
  norm := norm1854_valid
  time := time1854_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1855 : CellCertificate := {
  arc := arc022
  norm := norm1855
  time := time1855
  geometry := ⟨(49/100),(183001/250000),(479599/500000),(177213/200000)⟩
  tangent := ⟨148942,39919,97211⟩
}
theorem cell1855_valid : cell1855.Valid where
  arc := arc022_valid
  norm := norm1855_valid
  time := time1855_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1856 : CellCertificate := {
  arc := arc023
  norm := norm1856
  time := time1856
  geometry := ⟨(99/200),(183001/250000),(479599/500000),(177213/200000)⟩
  tangent := ⟨148942,39919,97211⟩
}
theorem cell1856_valid : cell1856.Valid where
  arc := arc023_valid
  norm := norm1856_valid
  time := time1856_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1857 : CellCertificate := {
  arc := arc025
  norm := norm1857
  time := time1857
  geometry := ⟨(1/2),(183001/250000),(479599/500000),(177213/200000)⟩
  tangent := ⟨148942,39919,97211⟩
}
theorem cell1857_valid : cell1857.Valid where
  arc := arc025_valid
  norm := norm1857_valid
  time := time1857_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1858 : CellCertificate := {
  arc := arc027
  norm := norm1858
  time := time1858
  geometry := ⟨(6289/12500),(762851/1000000),(478823/500000),(879929/1000000)⟩
  tangent := ⟨149548,40237,96946⟩
}
theorem cell1858_valid : cell1858.Valid where
  arc := arc027_valid
  norm := norm1858_valid
  time := time1858_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1859 : CellCertificate := {
  arc := arc029
  norm := norm1859
  time := time1859
  geometry := ⟨(81/160),(762851/1000000),(478823/500000),(879929/1000000)⟩
  tangent := ⟨149548,40237,96946⟩
}
theorem cell1859_valid : cell1859.Valid where
  arc := arc029_valid
  norm := norm1859_valid
  time := time1859_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch184
import all Strichartz.RadialEndpoint30NormBatch184
public import Strichartz.RadialAssembly30TimeBatch184
import all Strichartz.RadialAssembly30TimeBatch184

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1840 : CellCertificate := {
  arc := arc107
  norm := norm1840
  time := time1840
  geometry := ⟨1,(69/100),(464661/500000),(430771/500000)⟩
  tangent := ⟨145430,38088,98776⟩
}
theorem cell1840_valid : cell1840.Valid where
  arc := arc107_valid
  norm := norm1840_valid
  time := time1840_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1841 : CellCertificate := {
  arc := arc000
  norm := norm1841
  time := time1841
  geometry := ⟨(41/200),(21447/40000),(968411/1000000),(214973/250000)⟩
  tangent := ⟨131669,31123,105508⟩
}
theorem cell1841_valid : cell1841.Valid where
  arc := arc000_valid
  norm := norm1841_valid
  time := time1841_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1842 : CellCertificate := {
  arc := arc004
  norm := norm1842
  time := time1842
  geometry := ⟨(123/400),(21447/40000),(968411/1000000),(214973/250000)⟩
  tangent := ⟨131669,31123,105508⟩
}
theorem cell1842_valid : cell1842.Valid where
  arc := arc004_valid
  norm := norm1842_valid
  time := time1842_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1843 : CellCertificate := {
  arc := arc005
  norm := norm1843
  time := time1843
  geometry := ⟨(287/800),(21447/40000),(968411/1000000),(214973/250000)⟩
  tangent := ⟨131669,31123,105508⟩
}
theorem cell1843_valid : cell1843.Valid where
  arc := arc005_valid
  norm := norm1843_valid
  time := time1843_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1844 : CellCertificate := {
  arc := arc006
  norm := norm1844
  time := time1844
  geometry := ⟨(41/100),(21447/40000),(968411/1000000),(214973/250000)⟩
  tangent := ⟨131669,31123,105508⟩
}
theorem cell1844_valid : cell1844.Valid where
  arc := arc006_valid
  norm := norm1844_valid
  time := time1844_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1845 : CellCertificate := {
  arc := arc009
  norm := norm1845
  time := time1845
  geometry := ⟨(169/400),(81593/125000),(962349/1000000),(442033/500000)⟩
  tangent := ⟨144441,37576,99227⟩
}
theorem cell1845_valid : cell1845.Valid where
  arc := arc009_valid
  norm := norm1845_valid
  time := time1845_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1846 : CellCertificate := {
  arc := arc010
  norm := norm1846
  time := time1846
  geometry := ⟨(87/200),(81593/125000),(962349/1000000),(442033/500000)⟩
  tangent := ⟨144441,37576,99227⟩
}
theorem cell1846_valid : cell1846.Valid where
  arc := arc010_valid
  norm := norm1846_valid
  time := time1846_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1847 : CellCertificate := {
  arc := arc012
  norm := norm1847
  time := time1847
  geometry := ⟨(179/400),(81593/125000),(962349/1000000),(442033/500000)⟩
  tangent := ⟨144441,37576,99227⟩
}
theorem cell1847_valid : cell1847.Valid where
  arc := arc012_valid
  norm := norm1847_valid
  time := time1847_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1848 : CellCertificate := {
  arc := arc014
  norm := norm1848
  time := time1848
  geometry := ⟨(363/800),(81593/125000),(962349/1000000),(442033/500000)⟩
  tangent := ⟨144441,37576,99227⟩
}
theorem cell1848_valid : cell1848.Valid where
  arc := arc014_valid
  norm := norm1848_valid
  time := time1848_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1849 : CellCertificate := {
  arc := arc015
  norm := norm1849
  time := time1849
  geometry := ⟨(23/50),(81593/125000),(962349/1000000),(442033/500000)⟩
  tangent := ⟨144441,37576,99227⟩
}
theorem cell1849_valid : cell1849.Valid where
  arc := arc015_valid
  norm := norm1849_valid
  time := time1849_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch182
import all Strichartz.RadialEndpoint30NormBatch182
public import Strichartz.RadialAssembly30TimeBatch182
import all Strichartz.RadialAssembly30TimeBatch182

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1820 : CellCertificate := {
  arc := arc022
  norm := norm1820
  time := time1820
  geometry := ⟨(49/100),(731713/1000000),(239679/250000),(886107/1000000)⟩
  tangent := ⟨148276,39571,97502⟩
}
theorem cell1820_valid : cell1820.Valid where
  arc := arc022_valid
  norm := norm1820_valid
  time := time1820_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1821 : CellCertificate := {
  arc := arc023
  norm := norm1821
  time := time1821
  geometry := ⟨(99/200),(731713/1000000),(239679/250000),(886107/1000000)⟩
  tangent := ⟨148276,39571,97502⟩
}
theorem cell1821_valid : cell1821.Valid where
  arc := arc023_valid
  norm := norm1821_valid
  time := time1821_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1822 : CellCertificate := {
  arc := arc025
  norm := norm1822
  time := time1822
  geometry := ⟨(1/2),(731713/1000000),(239679/250000),(886107/1000000)⟩
  tangent := ⟨148276,39571,97502⟩
}
theorem cell1822_valid : cell1822.Valid where
  arc := arc025_valid
  norm := norm1822_valid
  time := time1822_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1823 : CellCertificate := {
  arc := arc027
  norm := norm1823
  time := time1823
  geometry := ⟨(81/160),(766199/1000000),(238947/250000),(220849/250000)⟩
  tangent := ⟨149537,40231,96951⟩
}
theorem cell1823_valid : cell1823.Valid where
  arc := arc027_valid
  norm := norm1823_valid
  time := time1823_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1824 : CellCertificate := {
  arc := arc031
  norm := norm1824
  time := time1824
  geometry := ⟨(41/80),(766199/1000000),(238947/250000),(220849/250000)⟩
  tangent := ⟨149537,40231,96951⟩
}
theorem cell1824_valid : cell1824.Valid where
  arc := arc031_valid
  norm := norm1824_valid
  time := time1824_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1825 : CellCertificate := {
  arc := arc035
  norm := norm1825
  time := time1825
  geometry := ⟨(83/160),(766199/1000000),(238947/250000),(220849/250000)⟩
  tangent := ⟨149537,40231,96951⟩
}
theorem cell1825_valid : cell1825.Valid where
  arc := arc035_valid
  norm := norm1825_valid
  time := time1825_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1826 : CellCertificate := {
  arc := arc037
  norm := norm1826
  time := time1826
  geometry := ⟨(21/40),(766199/1000000),(238947/250000),(220849/250000)⟩
  tangent := ⟨149537,40231,96951⟩
}
theorem cell1826_valid : cell1826.Valid where
  arc := arc037_valid
  norm := norm1826_valid
  time := time1826_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1827 : CellCertificate := {
  arc := arc039
  norm := norm1827
  time := time1827
  geometry := ⟨(17/32),(766199/1000000),(238947/250000),(220849/250000)⟩
  tangent := ⟨149537,40231,96951⟩
}
theorem cell1827_valid : cell1827.Valid where
  arc := arc039_valid
  norm := norm1827_valid
  time := time1827_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1828 : CellCertificate := {
  arc := arc043
  norm := norm1828
  time := time1828
  geometry := ⟨(43/80),(766199/1000000),(238947/250000),(220849/250000)⟩
  tangent := ⟨149537,40231,96951⟩
}
theorem cell1828_valid : cell1828.Valid where
  arc := arc043_valid
  norm := norm1828_valid
  time := time1828_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1829 : CellCertificate := {
  arc := arc047
  norm := norm1829
  time := time1829
  geometry := ⟨(87/160),(766199/1000000),(238947/250000),(220849/250000)⟩
  tangent := ⟨149537,40231,96951⟩
}
theorem cell1829_valid : cell1829.Valid where
  arc := arc047_valid
  norm := norm1829_valid
  time := time1829_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

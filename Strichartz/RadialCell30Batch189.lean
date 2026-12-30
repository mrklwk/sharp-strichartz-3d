module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch189
import all Strichartz.RadialEndpoint30NormBatch189
public import Strichartz.RadialAssembly30TimeBatch189
import all Strichartz.RadialAssembly30TimeBatch189

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1890 : CellCertificate := {
  arc := arc019
  norm := norm1890
  time := time1890
  geometry := ⟨(19/40),(728897/1000000),(60071/62500),(110311/125000)⟩
  tangent := ⟨148613,39747,97354⟩
}
theorem cell1890_valid : cell1890.Valid where
  arc := arc019_valid
  norm := norm1890_valid
  time := time1890_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1891 : CellCertificate := {
  arc := arc020
  norm := norm1891
  time := time1891
  geometry := ⟨(12/25),(728897/1000000),(60071/62500),(110311/125000)⟩
  tangent := ⟨148613,39747,97354⟩
}
theorem cell1891_valid : cell1891.Valid where
  arc := arc020_valid
  norm := norm1891_valid
  time := time1891_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1892 : CellCertificate := {
  arc := arc021
  norm := norm1892
  time := time1892
  geometry := ⟨(97/200),(728897/1000000),(60071/62500),(110311/125000)⟩
  tangent := ⟨148613,39747,97354⟩
}
theorem cell1892_valid : cell1892.Valid where
  arc := arc021_valid
  norm := norm1892_valid
  time := time1892_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1893 : CellCertificate := {
  arc := arc022
  norm := norm1893
  time := time1893
  geometry := ⟨(49/100),(728897/1000000),(60071/62500),(110311/125000)⟩
  tangent := ⟨148613,39747,97354⟩
}
theorem cell1893_valid : cell1893.Valid where
  arc := arc022_valid
  norm := norm1893_valid
  time := time1893_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1894 : CellCertificate := {
  arc := arc023
  norm := norm1894
  time := time1894
  geometry := ⟨(99/200),(728897/1000000),(60071/62500),(110311/125000)⟩
  tangent := ⟨148613,39747,97354⟩
}
theorem cell1894_valid : cell1894.Valid where
  arc := arc023_valid
  norm := norm1894_valid
  time := time1894_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1895 : CellCertificate := {
  arc := arc025
  norm := norm1895
  time := time1895
  geometry := ⟨(1/2),(728897/1000000),(60071/62500),(110311/125000)⟩
  tangent := ⟨148613,39747,97354⟩
}
theorem cell1895_valid : cell1895.Valid where
  arc := arc025_valid
  norm := norm1895_valid
  time := time1895_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1896 : CellCertificate := {
  arc := arc027
  norm := norm1896
  time := time1896
  geometry := ⟨(6289/12500),(189689/250000),(479731/500000),(43821/50000)⟩
  tangent := ⟨149363,40140,97026⟩
}
theorem cell1896_valid : cell1896.Valid where
  arc := arc027_valid
  norm := norm1896_valid
  time := time1896_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1897 : CellCertificate := {
  arc := arc029
  norm := norm1897
  time := time1897
  geometry := ⟨(81/160),(189689/250000),(479731/500000),(43821/50000)⟩
  tangent := ⟨149363,40140,97026⟩
}
theorem cell1897_valid : cell1897.Valid where
  arc := arc029_valid
  norm := norm1897_valid
  time := time1897_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1898 : CellCertificate := {
  arc := arc031
  norm := norm1898
  time := time1898
  geometry := ⟨(50937/100000),(189689/250000),(479731/500000),(43821/50000)⟩
  tangent := ⟨149363,40140,97026⟩
}
theorem cell1898_valid : cell1898.Valid where
  arc := arc031_valid
  norm := norm1898_valid
  time := time1898_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1899 : CellCertificate := {
  arc := arc033
  norm := norm1899
  time := time1899
  geometry := ⟨(41/80),(189689/250000),(479731/500000),(43821/50000)⟩
  tangent := ⟨149363,40140,97026⟩
}
theorem cell1899_valid : cell1899.Valid where
  arc := arc033_valid
  norm := norm1899_valid
  time := time1899_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch190
import all Strichartz.RadialEndpoint30NormBatch190
public import Strichartz.RadialAssembly30TimeBatch190
import all Strichartz.RadialAssembly30TimeBatch190

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1900 : CellCertificate := {
  arc := arc035
  norm := norm1900
  time := time1900
  geometry := ⟨(83/160),(189689/250000),(479731/500000),(43821/50000)⟩
  tangent := ⟨149363,40140,97026⟩
}
theorem cell1900_valid : cell1900.Valid where
  arc := arc035_valid
  norm := norm1900_valid
  time := time1900_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1901 : CellCertificate := {
  arc := arc037
  norm := norm1901
  time := time1901
  geometry := ⟨(21/40),(189689/250000),(479731/500000),(43821/50000)⟩
  tangent := ⟨149363,40140,97026⟩
}
theorem cell1901_valid : cell1901.Valid where
  arc := arc037_valid
  norm := norm1901_valid
  time := time1901_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1902 : CellCertificate := {
  arc := arc039
  norm := norm1902
  time := time1902
  geometry := ⟨(17/32),(189689/250000),(479731/500000),(43821/50000)⟩
  tangent := ⟨149363,40140,97026⟩
}
theorem cell1902_valid : cell1902.Valid where
  arc := arc039_valid
  norm := norm1902_valid
  time := time1902_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1903 : CellCertificate := {
  arc := arc043
  norm := norm1903
  time := time1903
  geometry := ⟨(43/80),(189689/250000),(479731/500000),(43821/50000)⟩
  tangent := ⟨149363,40140,97026⟩
}
theorem cell1903_valid : cell1903.Valid where
  arc := arc043_valid
  norm := norm1903_valid
  time := time1903_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1904 : CellCertificate := {
  arc := arc047
  norm := norm1904
  time := time1904
  geometry := ⟨(27031/50000),(189689/250000),(479731/500000),(43821/50000)⟩
  tangent := ⟨149363,40140,97026⟩
}
theorem cell1904_valid : cell1904.Valid where
  arc := arc047_valid
  norm := norm1904_valid
  time := time1904_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1905 : CellCertificate := {
  arc := arc049
  norm := norm1905
  time := time1905
  geometry := ⟨(87/160),(189689/250000),(479731/500000),(43821/50000)⟩
  tangent := ⟨149363,40140,97026⟩
}
theorem cell1905_valid : cell1905.Valid where
  arc := arc049_valid
  norm := norm1905_valid
  time := time1905_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1906 : CellCertificate := {
  arc := arc053
  norm := norm1906
  time := time1906
  geometry := ⟨(54687/100000),(189689/250000),(479731/500000),(43821/50000)⟩
  tangent := ⟨149363,40140,97026⟩
}
theorem cell1906_valid : cell1906.Valid where
  arc := arc053_valid
  norm := norm1906_valid
  time := time1906_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1907 : CellCertificate := {
  arc := arc059
  norm := norm1907
  time := time1907
  geometry := ⟨(11/20),(189689/250000),(479731/500000),(43821/50000)⟩
  tangent := ⟨149363,40140,97026⟩
}
theorem cell1907_valid : cell1907.Valid where
  arc := arc059_valid
  norm := norm1907_valid
  time := time1907_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1908 : CellCertificate := {
  arc := arc069
  norm := norm1908
  time := time1908
  geometry := ⟨(89/160),(195487/250000),(478113/500000),(871839/1000000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1908_valid : cell1908.Valid where
  arc := arc069_valid
  norm := norm1908_valid
  time := time1908_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1909 : CellCertificate := {
  arc := arc078
  norm := norm1909
  time := time1909
  geometry := ⟨(9/16),(195487/250000),(478113/500000),(871839/1000000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1909_valid : cell1909.Valid where
  arc := arc078_valid
  norm := norm1909_valid
  time := time1909_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

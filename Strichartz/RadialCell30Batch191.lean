module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch191
import all Strichartz.RadialEndpoint30NormBatch191
public import Strichartz.RadialAssembly30TimeBatch191
import all Strichartz.RadialAssembly30TimeBatch191

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1910 : CellCertificate := {
  arc := arc082
  norm := norm1910
  time := time1910
  geometry := ⟨(91/160),(195487/250000),(478113/500000),(871839/1000000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1910_valid : cell1910.Valid where
  arc := arc082_valid
  norm := norm1910_valid
  time := time1910_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1911 : CellCertificate := {
  arc := arc085
  norm := norm1911
  time := time1911
  geometry := ⟨(23/40),(195487/250000),(478113/500000),(871839/1000000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1911_valid : cell1911.Valid where
  arc := arc085_valid
  norm := norm1911_valid
  time := time1911_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1912 : CellCertificate := {
  arc := arc087
  norm := norm1912
  time := time1912
  geometry := ⟨(47/80),(195487/250000),(478113/500000),(871839/1000000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1912_valid : cell1912.Valid where
  arc := arc087_valid
  norm := norm1912_valid
  time := time1912_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1913 : CellCertificate := {
  arc := arc091
  norm := norm1913
  time := time1913
  geometry := ⟨(3/5),(195487/250000),(478113/500000),(871839/1000000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1913_valid : cell1913.Valid where
  arc := arc091_valid
  norm := norm1913_valid
  time := time1913_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1914 : CellCertificate := {
  arc := arc095
  norm := norm1914
  time := time1914
  geometry := ⟨(31/50),(202573/250000),(2377/2500),(217101/250000)⟩
  tangent := ⟨150071,40512,96718⟩
}
theorem cell1914_valid : cell1914.Valid where
  arc := arc095_valid
  norm := norm1914_valid
  time := time1914_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1915 : CellCertificate := {
  arc := arc100
  norm := norm1915
  time := time1915
  geometry := ⟨(16/25),(202573/250000),(2377/2500),(217101/250000)⟩
  tangent := ⟨150071,40512,96718⟩
}
theorem cell1915_valid : cell1915.Valid where
  arc := arc100_valid
  norm := norm1915_valid
  time := time1915_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1916 : CellCertificate := {
  arc := arc102
  norm := norm1916
  time := time1916
  geometry := ⟨(17/25),(202573/250000),(2377/2500),(217101/250000)⟩
  tangent := ⟨150071,40512,96718⟩
}
theorem cell1916_valid : cell1916.Valid where
  arc := arc102_valid
  norm := norm1916_valid
  time := time1916_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1917 : CellCertificate := {
  arc := arc105
  norm := norm1917
  time := time1917
  geometry := ⟨(4/5),(854909/1000000),(940747/1000000),(54233/62500)⟩
  tangent := ⟨150142,40549,96688⟩
}
theorem cell1917_valid : cell1917.Valid where
  arc := arc105_valid
  norm := norm1917_valid
  time := time1917_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1918 : CellCertificate := {
  arc := arc107
  norm := norm1918
  time := time1918
  geometry := ⟨1,(69/100),(929567/1000000),(863149/1000000)⟩
  tangent := ⟨147752,39297,97734⟩
}
theorem cell1918_valid : cell1918.Valid where
  arc := arc107_valid
  norm := norm1918_valid
  time := time1918_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1919 : CellCertificate := {
  arc := arc000
  norm := norm1919
  time := time1919
  geometry := ⟨(41/200),(134687/250000),(968167/1000000),(863081/1000000)⟩
  tangent := ⟨133645,32100,104477⟩
}
theorem cell1919_valid : cell1919.Valid where
  arc := arc000_valid
  norm := norm1919_valid
  time := time1919_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

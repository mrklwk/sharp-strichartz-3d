module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch187
import all Strichartz.RadialEndpoint30NormBatch187
public import Strichartz.RadialAssembly30TimeBatch187
import all Strichartz.RadialAssembly30TimeBatch187

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1870 : CellCertificate := {
  arc := arc082
  norm := norm1870
  time := time1870
  geometry := ⟨(91/160),(785401/1000000),(95441/100000),(875363/1000000)⟩
  tangent := ⟨149718,40327,96871⟩
}
theorem cell1870_valid : cell1870.Valid where
  arc := arc082_valid
  norm := norm1870_valid
  time := time1870_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1871 : CellCertificate := {
  arc := arc085
  norm := norm1871
  time := time1871
  geometry := ⟨(23/40),(785401/1000000),(95441/100000),(875363/1000000)⟩
  tangent := ⟨149718,40327,96871⟩
}
theorem cell1871_valid : cell1871.Valid where
  arc := arc085_valid
  norm := norm1871_valid
  time := time1871_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1872 : CellCertificate := {
  arc := arc087
  norm := norm1872
  time := time1872
  geometry := ⟨(47/80),(785401/1000000),(95441/100000),(875363/1000000)⟩
  tangent := ⟨149718,40327,96871⟩
}
theorem cell1872_valid : cell1872.Valid where
  arc := arc087_valid
  norm := norm1872_valid
  time := time1872_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1873 : CellCertificate := {
  arc := arc091
  norm := norm1873
  time := time1873
  geometry := ⟨(3/5),(785401/1000000),(95441/100000),(875363/1000000)⟩
  tangent := ⟨149718,40327,96871⟩
}
theorem cell1873_valid : cell1873.Valid where
  arc := arc091_valid
  norm := norm1873_valid
  time := time1873_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1874 : CellCertificate := {
  arc := arc095
  norm := norm1874
  time := time1874
  geometry := ⟨(31/50),(50803/62500),(949013/1000000),(435981/500000)⟩
  tangent := ⟨150142,40549,96688⟩
}
theorem cell1874_valid : cell1874.Valid where
  arc := arc095_valid
  norm := norm1874_valid
  time := time1874_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1875 : CellCertificate := {
  arc := arc100
  norm := norm1875
  time := time1875
  geometry := ⟨(16/25),(50803/62500),(949013/1000000),(435981/500000)⟩
  tangent := ⟨150142,40549,96688⟩
}
theorem cell1875_valid : cell1875.Valid where
  arc := arc100_valid
  norm := norm1875_valid
  time := time1875_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1876 : CellCertificate := {
  arc := arc102
  norm := norm1876
  time := time1876
  geometry := ⟨(17/25),(50803/62500),(949013/1000000),(435981/500000)⟩
  tangent := ⟨150142,40549,96688⟩
}
theorem cell1876_valid : cell1876.Valid where
  arc := arc102_valid
  norm := norm1876_valid
  time := time1876_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1877 : CellCertificate := {
  arc := arc105
  norm := norm1877
  time := time1877
  geometry := ⟨(4/5),(171049/200000),(187781/200000),(435617/500000)⟩
  tangent := ⟨150322,40644,96610⟩
}
theorem cell1877_valid : cell1877.Valid where
  arc := arc105_valid
  norm := norm1877_valid
  time := time1877_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1878 : CellCertificate := {
  arc := arc107
  norm := norm1878
  time := time1878
  geometry := ⟨1,(69/100),(185889/200000),(431181/500000)⟩
  tangent := ⟨146607,38700,98244⟩
}
theorem cell1878_valid : cell1878.Valid where
  arc := arc107_valid
  norm := norm1878_valid
  time := time1878_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1879 : CellCertificate := {
  arc := arc000
  norm := norm1879
  time := time1879
  geometry := ⟨(41/200),(537153/1000000),(48421/50000),(172251/200000)⟩
  tangent := ⟨133641,32098,104479⟩
}
theorem cell1879_valid : cell1879.Valid where
  arc := arc000_valid
  norm := norm1879_valid
  time := time1879_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

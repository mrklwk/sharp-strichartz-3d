module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch186
import all Strichartz.RadialEndpoint30NormBatch186
public import Strichartz.RadialAssembly30TimeBatch186
import all Strichartz.RadialAssembly30TimeBatch186

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1860 : CellCertificate := {
  arc := arc031
  norm := norm1860
  time := time1860
  geometry := ⟨(41/80),(762851/1000000),(478823/500000),(879929/1000000)⟩
  tangent := ⟨149548,40237,96946⟩
}
theorem cell1860_valid : cell1860.Valid where
  arc := arc031_valid
  norm := norm1860_valid
  time := time1860_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1861 : CellCertificate := {
  arc := arc035
  norm := norm1861
  time := time1861
  geometry := ⟨(83/160),(762851/1000000),(478823/500000),(879929/1000000)⟩
  tangent := ⟨149548,40237,96946⟩
}
theorem cell1861_valid : cell1861.Valid where
  arc := arc035_valid
  norm := norm1861_valid
  time := time1861_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1862 : CellCertificate := {
  arc := arc037
  norm := norm1862
  time := time1862
  geometry := ⟨(21/40),(762851/1000000),(478823/500000),(879929/1000000)⟩
  tangent := ⟨149548,40237,96946⟩
}
theorem cell1862_valid : cell1862.Valid where
  arc := arc037_valid
  norm := norm1862_valid
  time := time1862_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1863 : CellCertificate := {
  arc := arc039
  norm := norm1863
  time := time1863
  geometry := ⟨(17/32),(762851/1000000),(478823/500000),(879929/1000000)⟩
  tangent := ⟨149548,40237,96946⟩
}
theorem cell1863_valid : cell1863.Valid where
  arc := arc039_valid
  norm := norm1863_valid
  time := time1863_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1864 : CellCertificate := {
  arc := arc043
  norm := norm1864
  time := time1864
  geometry := ⟨(43/80),(762851/1000000),(478823/500000),(879929/1000000)⟩
  tangent := ⟨149548,40237,96946⟩
}
theorem cell1864_valid : cell1864.Valid where
  arc := arc043_valid
  norm := norm1864_valid
  time := time1864_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1865 : CellCertificate := {
  arc := arc047
  norm := norm1865
  time := time1865
  geometry := ⟨(87/160),(762851/1000000),(478823/500000),(879929/1000000)⟩
  tangent := ⟨149548,40237,96946⟩
}
theorem cell1865_valid : cell1865.Valid where
  arc := arc047_valid
  norm := norm1865_valid
  time := time1865_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1866 : CellCertificate := {
  arc := arc053
  norm := norm1866
  time := time1866
  geometry := ⟨(54687/100000),(762851/1000000),(478823/500000),(879929/1000000)⟩
  tangent := ⟨149548,40237,96946⟩
}
theorem cell1866_valid : cell1866.Valid where
  arc := arc053_valid
  norm := norm1866_valid
  time := time1866_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1867 : CellCertificate := {
  arc := arc059
  norm := norm1867
  time := time1867
  geometry := ⟨(11/20),(762851/1000000),(478823/500000),(879929/1000000)⟩
  tangent := ⟨149548,40237,96946⟩
}
theorem cell1867_valid : cell1867.Valid where
  arc := arc059_valid
  norm := norm1867_valid
  time := time1867_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1868 : CellCertificate := {
  arc := arc069
  norm := norm1868
  time := time1868
  geometry := ⟨(89/160),(785401/1000000),(95441/100000),(875363/1000000)⟩
  tangent := ⟨149718,40327,96871⟩
}
theorem cell1868_valid : cell1868.Valid where
  arc := arc069_valid
  norm := norm1868_valid
  time := time1868_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1869 : CellCertificate := {
  arc := arc078
  norm := norm1869
  time := time1869
  geometry := ⟨(9/16),(785401/1000000),(95441/100000),(875363/1000000)⟩
  tangent := ⟨149718,40327,96871⟩
}
theorem cell1869_valid : cell1869.Valid where
  arc := arc078_valid
  norm := norm1869_valid
  time := time1869_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

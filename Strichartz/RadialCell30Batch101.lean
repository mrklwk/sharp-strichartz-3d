module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch101
import all Strichartz.RadialEndpoint30NormBatch101
public import Strichartz.RadialAssembly30TimeBatch101
import all Strichartz.RadialAssembly30TimeBatch101

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1010 : CellCertificate := {
  arc := arc035
  norm := norm1010
  time := time1010
  geometry := ⟨(25781/50000),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1010_valid : cell1010.Valid where
  arc := arc035_valid
  norm := norm1010_valid
  time := time1010_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1011 : CellCertificate := {
  arc := arc036
  norm := norm1011
  time := time1011
  geometry := ⟨(83/160),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1011_valid : cell1011.Valid where
  arc := arc036_valid
  norm := norm1011_valid
  time := time1011_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1012 : CellCertificate := {
  arc := arc037
  norm := norm1012
  time := time1012
  geometry := ⟨(52187/100000),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1012_valid : cell1012.Valid where
  arc := arc037_valid
  norm := norm1012_valid
  time := time1012_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1013 : CellCertificate := {
  arc := arc038
  norm := norm1013
  time := time1013
  geometry := ⟨(21/40),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1013_valid : cell1013.Valid where
  arc := arc038_valid
  norm := norm1013_valid
  time := time1013_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1014 : CellCertificate := {
  arc := arc039
  norm := norm1014
  time := time1014
  geometry := ⟨(13203/25000),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1014_valid : cell1014.Valid where
  arc := arc039_valid
  norm := norm1014_valid
  time := time1014_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1015 : CellCertificate := {
  arc := arc041
  norm := norm1015
  time := time1015
  geometry := ⟨(17/32),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1015_valid : cell1015.Valid where
  arc := arc041_valid
  norm := norm1015_valid
  time := time1015_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1016 : CellCertificate := {
  arc := arc043
  norm := norm1016
  time := time1016
  geometry := ⟨(53437/100000),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1016_valid : cell1016.Valid where
  arc := arc043_valid
  norm := norm1016_valid
  time := time1016_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1017 : CellCertificate := {
  arc := arc045
  norm := norm1017
  time := time1017
  geometry := ⟨(43/80),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1017_valid : cell1017.Valid where
  arc := arc045_valid
  norm := norm1017_valid
  time := time1017_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1018 : CellCertificate := {
  arc := arc047
  norm := norm1018
  time := time1018
  geometry := ⟨(26953/50000),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1018_valid : cell1018.Valid where
  arc := arc047_valid
  norm := norm1018_valid
  time := time1018_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1019 : CellCertificate := {
  arc := arc048
  norm := norm1019
  time := time1019
  geometry := ⟨(27031/50000),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1019_valid : cell1019.Valid where
  arc := arc048_valid
  norm := norm1019_valid
  time := time1019_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

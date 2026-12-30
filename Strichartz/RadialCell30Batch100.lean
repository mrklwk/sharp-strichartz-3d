module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch100
import all Strichartz.RadialEndpoint30NormBatch100
public import Strichartz.RadialAssembly30TimeBatch100
import all Strichartz.RadialAssembly30TimeBatch100

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1000 : CellCertificate := {
  arc := arc021
  norm := norm1000
  time := time1000
  geometry := ⟨(97/200),(137723/200000),(960659/1000000),(174401/200000)⟩
  tangent := ⟨135610,33079,103476⟩
}
theorem cell1000_valid : cell1000.Valid where
  arc := arc021_valid
  norm := norm1000_valid
  time := time1000_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1001 : CellCertificate := {
  arc := arc022
  norm := norm1001
  time := time1001
  geometry := ⟨(49/100),(137723/200000),(960659/1000000),(174401/200000)⟩
  tangent := ⟨135610,33079,103476⟩
}
theorem cell1001_valid : cell1001.Valid where
  arc := arc022_valid
  norm := norm1001_valid
  time := time1001_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1002 : CellCertificate := {
  arc := arc023
  norm := norm1002
  time := time1002
  geometry := ⟨(99/200),(137723/200000),(960659/1000000),(174401/200000)⟩
  tangent := ⟨135610,33079,103476⟩
}
theorem cell1002_valid : cell1002.Valid where
  arc := arc023_valid
  norm := norm1002_valid
  time := time1002_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1003 : CellCertificate := {
  arc := arc025
  norm := norm1003
  time := time1003
  geometry := ⟨(199/400),(137723/200000),(960659/1000000),(174401/200000)⟩
  tangent := ⟨135610,33079,103476⟩
}
theorem cell1003_valid : cell1003.Valid where
  arc := arc025_valid
  norm := norm1003_valid
  time := time1003_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1004 : CellCertificate := {
  arc := arc026
  norm := norm1004
  time := time1004
  geometry := ⟨(1/2),(137723/200000),(960659/1000000),(174401/200000)⟩
  tangent := ⟨135610,33079,103476⟩
}
theorem cell1004_valid : cell1004.Valid where
  arc := arc026_valid
  norm := norm1004_valid
  time := time1004_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1005 : CellCertificate := {
  arc := arc027
  norm := norm1005
  time := time1005
  geometry := ⟨(12539/25000),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1005_valid : cell1005.Valid where
  arc := arc027_valid
  norm := norm1005_valid
  time := time1005_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1006 : CellCertificate := {
  arc := arc028
  norm := norm1006
  time := time1006
  geometry := ⟨(6289/12500),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1006_valid : cell1006.Valid where
  arc := arc028_valid
  norm := norm1006_valid
  time := time1006_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1007 : CellCertificate := {
  arc := arc029
  norm := norm1007
  time := time1007
  geometry := ⟨(81/160),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1007_valid : cell1007.Valid where
  arc := arc029_valid
  norm := norm1007_valid
  time := time1007_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1008 : CellCertificate := {
  arc := arc031
  norm := norm1008
  time := time1008
  geometry := ⟨(50937/100000),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1008_valid : cell1008.Valid where
  arc := arc031_valid
  norm := norm1008_valid
  time := time1008_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1009 : CellCertificate := {
  arc := arc033
  norm := norm1009
  time := time1009
  geometry := ⟨(41/80),(745627/1000000),(960631/1000000),(863599/1000000)⟩
  tangent := ⟨135647,33098,103456⟩
}
theorem cell1009_valid : cell1009.Valid where
  arc := arc033_valid
  norm := norm1009_valid
  time := time1009_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

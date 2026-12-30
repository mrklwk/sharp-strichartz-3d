module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch068
import all Strichartz.RadialEndpoint30NormBatch068
public import Strichartz.RadialAssembly30TimeBatch068
import all Strichartz.RadialAssembly30TimeBatch068

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0680 : CellCertificate := {
  arc := arc021
  norm := norm0680
  time := time0680
  geometry := ⟨(97/200),(67671/100000),(480081/500000),(866591/1000000)⟩
  tangent := ⟨116722,24052,114126⟩
}
theorem cell0680_valid : cell0680.Valid where
  arc := arc021_valid
  norm := norm0680_valid
  time := time0680_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0681 : CellCertificate := {
  arc := arc022
  norm := norm0681
  time := time0681
  geometry := ⟨(49/100),(67671/100000),(480081/500000),(866591/1000000)⟩
  tangent := ⟨116722,24052,114126⟩
}
theorem cell0681_valid : cell0681.Valid where
  arc := arc022_valid
  norm := norm0681_valid
  time := time0681_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0682 : CellCertificate := {
  arc := arc023
  norm := norm0682
  time := time0682
  geometry := ⟨(99/200),(67671/100000),(480081/500000),(866591/1000000)⟩
  tangent := ⟨116722,24052,114126⟩
}
theorem cell0682_valid : cell0682.Valid where
  arc := arc023_valid
  norm := norm0682_valid
  time := time0682_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0683 : CellCertificate := {
  arc := arc025
  norm := norm0683
  time := time0683
  geometry := ⟨(199/400),(67671/100000),(480081/500000),(866591/1000000)⟩
  tangent := ⟨116722,24052,114126⟩
}
theorem cell0683_valid : cell0683.Valid where
  arc := arc025_valid
  norm := norm0683_valid
  time := time0683_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0684 : CellCertificate := {
  arc := arc026
  norm := norm0684
  time := time0684
  geometry := ⟨(1/2),(67671/100000),(480081/500000),(866591/1000000)⟩
  tangent := ⟨116722,24052,114126⟩
}
theorem cell0684_valid : cell0684.Valid where
  arc := arc026_valid
  norm := norm0684_valid
  time := time0684_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0685 : CellCertificate := {
  arc := arc027
  norm := norm0685
  time := time0685
  geometry := ⟨(6289/12500),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0685_valid : cell0685.Valid where
  arc := arc027_valid
  norm := norm0685_valid
  time := time0685_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0686 : CellCertificate := {
  arc := arc029
  norm := norm0686
  time := time0686
  geometry := ⟨(81/160),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0686_valid : cell0686.Valid where
  arc := arc029_valid
  norm := norm0686_valid
  time := time0686_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0687 : CellCertificate := {
  arc := arc031
  norm := norm0687
  time := time0687
  geometry := ⟨(50937/100000),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0687_valid : cell0687.Valid where
  arc := arc031_valid
  norm := norm0687_valid
  time := time0687_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0688 : CellCertificate := {
  arc := arc033
  norm := norm0688
  time := time0688
  geometry := ⟨(41/80),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0688_valid : cell0688.Valid where
  arc := arc033_valid
  norm := norm0688_valid
  time := time0688_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0689 : CellCertificate := {
  arc := arc035
  norm := norm0689
  time := time0689
  geometry := ⟨(25781/50000),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0689_valid : cell0689.Valid where
  arc := arc035_valid
  norm := norm0689_valid
  time := time0689_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

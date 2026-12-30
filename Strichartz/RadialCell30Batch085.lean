module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch085
import all Strichartz.RadialEndpoint30NormBatch085
public import Strichartz.RadialAssembly30TimeBatch085
import all Strichartz.RadialAssembly30TimeBatch085

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0850 : CellCertificate := {
  arc := arc035
  norm := norm0850
  time := time0850
  geometry := ⟨(25781/50000),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0850_valid : cell0850.Valid where
  arc := arc035_valid
  norm := norm0850_valid
  time := time0850_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0851 : CellCertificate := {
  arc := arc036
  norm := norm0851
  time := time0851
  geometry := ⟨(83/160),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0851_valid : cell0851.Valid where
  arc := arc036_valid
  norm := norm0851_valid
  time := time0851_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0852 : CellCertificate := {
  arc := arc037
  norm := norm0852
  time := time0852
  geometry := ⟨(52187/100000),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0852_valid : cell0852.Valid where
  arc := arc037_valid
  norm := norm0852_valid
  time := time0852_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0853 : CellCertificate := {
  arc := arc038
  norm := norm0853
  time := time0853
  geometry := ⟨(21/40),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0853_valid : cell0853.Valid where
  arc := arc038_valid
  norm := norm0853_valid
  time := time0853_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0854 : CellCertificate := {
  arc := arc039
  norm := norm0854
  time := time0854
  geometry := ⟨(13203/25000),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0854_valid : cell0854.Valid where
  arc := arc039_valid
  norm := norm0854_valid
  time := time0854_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0855 : CellCertificate := {
  arc := arc041
  norm := norm0855
  time := time0855
  geometry := ⟨(17/32),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0855_valid : cell0855.Valid where
  arc := arc041_valid
  norm := norm0855_valid
  time := time0855_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0856 : CellCertificate := {
  arc := arc043
  norm := norm0856
  time := time0856
  geometry := ⟨(53437/100000),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0856_valid : cell0856.Valid where
  arc := arc043_valid
  norm := norm0856_valid
  time := time0856_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0857 : CellCertificate := {
  arc := arc045
  norm := norm0857
  time := time0857
  geometry := ⟨(43/80),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0857_valid : cell0857.Valid where
  arc := arc045_valid
  norm := norm0857_valid
  time := time0857_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0858 : CellCertificate := {
  arc := arc047
  norm := norm0858
  time := time0858
  geometry := ⟨(27031/50000),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0858_valid : cell0858.Valid where
  arc := arc047_valid
  norm := norm0858_valid
  time := time0858_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0859 : CellCertificate := {
  arc := arc049
  norm := norm0859
  time := time0859
  geometry := ⟨(27109/50000),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0859_valid : cell0859.Valid where
  arc := arc049_valid
  norm := norm0859_valid
  time := time0859_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

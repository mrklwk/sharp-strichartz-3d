module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch057
import all Strichartz.RadialEndpoint30NormBatch057
public import Strichartz.RadialAssembly30TimeBatch057
import all Strichartz.RadialAssembly30TimeBatch057

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0570 : CellCertificate := {
  arc := arc033
  norm := norm0570
  time := time0570
  geometry := ⟨(41/80),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0570_valid : cell0570.Valid where
  arc := arc033_valid
  norm := norm0570_valid
  time := time0570_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0571 : CellCertificate := {
  arc := arc035
  norm := norm0571
  time := time0571
  geometry := ⟨(25781/50000),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0571_valid : cell0571.Valid where
  arc := arc035_valid
  norm := norm0571_valid
  time := time0571_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0572 : CellCertificate := {
  arc := arc036
  norm := norm0572
  time := time0572
  geometry := ⟨(83/160),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0572_valid : cell0572.Valid where
  arc := arc036_valid
  norm := norm0572_valid
  time := time0572_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0573 : CellCertificate := {
  arc := arc037
  norm := norm0573
  time := time0573
  geometry := ⟨(52187/100000),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0573_valid : cell0573.Valid where
  arc := arc037_valid
  norm := norm0573_valid
  time := time0573_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0574 : CellCertificate := {
  arc := arc038
  norm := norm0574
  time := time0574
  geometry := ⟨(21/40),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0574_valid : cell0574.Valid where
  arc := arc038_valid
  norm := norm0574_valid
  time := time0574_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0575 : CellCertificate := {
  arc := arc039
  norm := norm0575
  time := time0575
  geometry := ⟨(13203/25000),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0575_valid : cell0575.Valid where
  arc := arc039_valid
  norm := norm0575_valid
  time := time0575_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0576 : CellCertificate := {
  arc := arc041
  norm := norm0576
  time := time0576
  geometry := ⟨(17/32),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0576_valid : cell0576.Valid where
  arc := arc041_valid
  norm := norm0576_valid
  time := time0576_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0577 : CellCertificate := {
  arc := arc043
  norm := norm0577
  time := time0577
  geometry := ⟨(53437/100000),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0577_valid : cell0577.Valid where
  arc := arc043_valid
  norm := norm0577_valid
  time := time0577_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0578 : CellCertificate := {
  arc := arc045
  norm := norm0578
  time := time0578
  geometry := ⟨(43/80),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0578_valid : cell0578.Valid where
  arc := arc045_valid
  norm := norm0578_valid
  time := time0578_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0579 : CellCertificate := {
  arc := arc047
  norm := norm0579
  time := time0579
  geometry := ⟨(26953/50000),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0579_valid : cell0579.Valid where
  arc := arc047_valid
  norm := norm0579_valid
  time := time0579_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

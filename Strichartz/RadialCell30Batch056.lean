module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch056
import all Strichartz.RadialEndpoint30NormBatch056
public import Strichartz.RadialAssembly30TimeBatch056
import all Strichartz.RadialAssembly30TimeBatch056

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0560 : CellCertificate := {
  arc := arc017
  norm := norm0560
  time := time0560
  geometry := ⟨(47/100),(84003/125000),(239997/250000),(864839/1000000)⟩
  tangent := ⟨111539,21750,117507⟩
}
theorem cell0560_valid : cell0560.Valid where
  arc := arc017_valid
  norm := norm0560_valid
  time := time0560_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0561 : CellCertificate := {
  arc := arc019
  norm := norm0561
  time := time0561
  geometry := ⟨(12/25),(84003/125000),(239997/250000),(864839/1000000)⟩
  tangent := ⟨111539,21750,117507⟩
}
theorem cell0561_valid : cell0561.Valid where
  arc := arc019_valid
  norm := norm0561_valid
  time := time0561_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0562 : CellCertificate := {
  arc := arc021
  norm := norm0562
  time := time0562
  geometry := ⟨(97/200),(84003/125000),(239997/250000),(864839/1000000)⟩
  tangent := ⟨111539,21750,117507⟩
}
theorem cell0562_valid : cell0562.Valid where
  arc := arc021_valid
  norm := norm0562_valid
  time := time0562_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0563 : CellCertificate := {
  arc := arc022
  norm := norm0563
  time := time0563
  geometry := ⟨(49/100),(84003/125000),(239997/250000),(864839/1000000)⟩
  tangent := ⟨111539,21750,117507⟩
}
theorem cell0563_valid : cell0563.Valid where
  arc := arc022_valid
  norm := norm0563_valid
  time := time0563_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0564 : CellCertificate := {
  arc := arc023
  norm := norm0564
  time := time0564
  geometry := ⟨(99/200),(84003/125000),(239997/250000),(864839/1000000)⟩
  tangent := ⟨111539,21750,117507⟩
}
theorem cell0564_valid : cell0564.Valid where
  arc := arc023_valid
  norm := norm0564_valid
  time := time0564_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0565 : CellCertificate := {
  arc := arc025
  norm := norm0565
  time := time0565
  geometry := ⟨(199/400),(84003/125000),(239997/250000),(864839/1000000)⟩
  tangent := ⟨111539,21750,117507⟩
}
theorem cell0565_valid : cell0565.Valid where
  arc := arc025_valid
  norm := norm0565_valid
  time := time0565_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0566 : CellCertificate := {
  arc := arc026
  norm := norm0566
  time := time0566
  geometry := ⟨(1/2),(84003/125000),(239997/250000),(864839/1000000)⟩
  tangent := ⟨111539,21750,117507⟩
}
theorem cell0566_valid : cell0566.Valid where
  arc := arc026_valid
  norm := norm0566_valid
  time := time0566_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0567 : CellCertificate := {
  arc := arc027
  norm := norm0567
  time := time0567
  geometry := ⟨(6289/12500),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0567_valid : cell0567.Valid where
  arc := arc027_valid
  norm := norm0567_valid
  time := time0567_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0568 : CellCertificate := {
  arc := arc029
  norm := norm0568
  time := time0568
  geometry := ⟨(81/160),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0568_valid : cell0568.Valid where
  arc := arc029_valid
  norm := norm0568_valid
  time := time0568_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0569 : CellCertificate := {
  arc := arc031
  norm := norm0569
  time := time0569
  geometry := ⟨(50937/100000),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0569_valid : cell0569.Valid where
  arc := arc031_valid
  norm := norm0569_valid
  time := time0569_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

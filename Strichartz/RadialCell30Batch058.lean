module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch058
import all Strichartz.RadialEndpoint30NormBatch058
public import Strichartz.RadialAssembly30TimeBatch058
import all Strichartz.RadialAssembly30TimeBatch058

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0580 : CellCertificate := {
  arc := arc048
  norm := norm0580
  time := time0580
  geometry := ⟨(27031/50000),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0580_valid : cell0580.Valid where
  arc := arc048_valid
  norm := norm0580_valid
  time := time0580_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0581 : CellCertificate := {
  arc := arc049
  norm := norm0581
  time := time0581
  geometry := ⟨(27109/50000),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0581_valid : cell0581.Valid where
  arc := arc049_valid
  norm := norm0581_valid
  time := time0581_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0582 : CellCertificate := {
  arc := arc051
  norm := norm0582
  time := time0582
  geometry := ⟨(87/160),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0582_valid : cell0582.Valid where
  arc := arc051_valid
  norm := norm0582_valid
  time := time0582_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0583 : CellCertificate := {
  arc := arc053
  norm := norm0583
  time := time0583
  geometry := ⟨(54531/100000),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0583_valid : cell0583.Valid where
  arc := arc053_valid
  norm := norm0583_valid
  time := time0583_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0584 : CellCertificate := {
  arc := arc055
  norm := norm0584
  time := time0584
  geometry := ⟨(54687/100000),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0584_valid : cell0584.Valid where
  arc := arc055_valid
  norm := norm0584_valid
  time := time0584_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0585 : CellCertificate := {
  arc := arc059
  norm := norm0585
  time := time0585
  geometry := ⟨(54843/100000),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0585_valid : cell0585.Valid where
  arc := arc059_valid
  norm := norm0585_valid
  time := time0585_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0586 : CellCertificate := {
  arc := arc063
  norm := norm0586
  time := time0586
  geometry := ⟨(54921/100000),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0586_valid : cell0586.Valid where
  arc := arc063_valid
  norm := norm0586_valid
  time := time0586_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0587 : CellCertificate := {
  arc := arc065
  norm := norm0587
  time := time0587
  geometry := ⟨(11/20),(735573/1000000),(960297/1000000),(855167/1000000)⟩
  tangent := ⟨111527,21744,117517⟩
}
theorem cell0587_valid : cell0587.Valid where
  arc := arc065_valid
  norm := norm0587_valid
  time := time0587_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0588 : CellCertificate := {
  arc := arc069
  norm := norm0588
  time := time0588
  geometry := ⟨(13789/25000),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0588_valid : cell0588.Valid where
  arc := arc069_valid
  norm := norm0588_valid
  time := time0588_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0589 : CellCertificate := {
  arc := arc073
  norm := norm0589
  time := time0589
  geometry := ⟨(3457/6250),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0589_valid : cell0589.Valid where
  arc := arc073_valid
  norm := norm0589_valid
  time := time0589_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

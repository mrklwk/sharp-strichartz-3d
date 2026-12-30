module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch071
import all Strichartz.RadialEndpoint30NormBatch071
public import Strichartz.RadialAssembly30TimeBatch071
import all Strichartz.RadialAssembly30TimeBatch071

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0710 : CellCertificate := {
  arc := arc084
  norm := norm0710
  time := time0710
  geometry := ⟨(91/160),(192567/250000),(478951/500000),(851433/1000000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell0710_valid : cell0710.Valid where
  arc := arc084_valid
  norm := norm0710_valid
  time := time0710_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0711 : CellCertificate := {
  arc := arc085
  norm := norm0711
  time := time0711
  geometry := ⟨(57187/100000),(192567/250000),(478951/500000),(851433/1000000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell0711_valid : cell0711.Valid where
  arc := arc085_valid
  norm := norm0711_valid
  time := time0711_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0712 : CellCertificate := {
  arc := arc086
  norm := norm0712
  time := time0712
  geometry := ⟨(23/40),(192567/250000),(478951/500000),(851433/1000000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell0712_valid : cell0712.Valid where
  arc := arc086_valid
  norm := norm0712_valid
  time := time0712_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0713 : CellCertificate := {
  arc := arc087
  norm := norm0713
  time := time0713
  geometry := ⟨(93/160),(192567/250000),(478951/500000),(851433/1000000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell0713_valid : cell0713.Valid where
  arc := arc087_valid
  norm := norm0713_valid
  time := time0713_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0714 : CellCertificate := {
  arc := arc089
  norm := norm0714
  time := time0714
  geometry := ⟨(47/80),(192567/250000),(478951/500000),(851433/1000000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell0714_valid : cell0714.Valid where
  arc := arc089_valid
  norm := norm0714_valid
  time := time0714_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0715 : CellCertificate := {
  arc := arc091
  norm := norm0715
  time := time0715
  geometry := ⟨(29531/50000),(192567/250000),(478951/500000),(851433/1000000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell0715_valid : cell0715.Valid where
  arc := arc091_valid
  norm := norm0715_valid
  time := time0715_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0716 : CellCertificate := {
  arc := arc092
  norm := norm0716
  time := time0716
  geometry := ⟨(19/32),(192567/250000),(478951/500000),(851433/1000000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell0716_valid : cell0716.Valid where
  arc := arc092_valid
  norm := norm0716_valid
  time := time0716_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0717 : CellCertificate := {
  arc := arc093
  norm := norm0717
  time := time0717
  geometry := ⟨(59687/100000),(192567/250000),(478951/500000),(851433/1000000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell0717_valid : cell0717.Valid where
  arc := arc093_valid
  norm := norm0717_valid
  time := time0717_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0718 : CellCertificate := {
  arc := arc094
  norm := norm0718
  time := time0718
  geometry := ⟨(3/5),(192567/250000),(478951/500000),(851433/1000000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell0718_valid : cell0718.Valid where
  arc := arc094_valid
  norm := norm0718_valid
  time := time0718_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0719 : CellCertificate := {
  arc := arc095
  norm := norm0719
  time := time0719
  geometry := ⟨(121/200),(801581/1000000),(190647/200000),(211731/250000)⟩
  tangent := ⟨116746,24063,114110⟩
}
theorem cell0719_valid : cell0719.Valid where
  arc := arc095_valid
  norm := norm0719_valid
  time := time0719_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

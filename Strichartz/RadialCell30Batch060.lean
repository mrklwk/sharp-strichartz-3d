module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch060
import all Strichartz.RadialEndpoint30NormBatch060
public import Strichartz.RadialAssembly30TimeBatch060
import all Strichartz.RadialAssembly30TimeBatch060

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0600 : CellCertificate := {
  arc := arc089
  norm := norm0600
  time := time0600
  geometry := ⟨(58437/100000),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0600_valid : cell0600.Valid where
  arc := arc089_valid
  norm := norm0600_valid
  time := time0600_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0601 : CellCertificate := {
  arc := arc090
  norm := norm0601
  time := time0601
  geometry := ⟨(47/80),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0601_valid : cell0601.Valid where
  arc := arc090_valid
  norm := norm0601_valid
  time := time0601_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0602 : CellCertificate := {
  arc := arc091
  norm := norm0602
  time := time0602
  geometry := ⟨(29531/50000),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0602_valid : cell0602.Valid where
  arc := arc091_valid
  norm := norm0602_valid
  time := time0602_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0603 : CellCertificate := {
  arc := arc092
  norm := norm0603
  time := time0603
  geometry := ⟨(19/32),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0603_valid : cell0603.Valid where
  arc := arc092_valid
  norm := norm0603_valid
  time := time0603_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0604 : CellCertificate := {
  arc := arc093
  norm := norm0604
  time := time0604
  geometry := ⟨(59687/100000),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0604_valid : cell0604.Valid where
  arc := arc093_valid
  norm := norm0604_valid
  time := time0604_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0605 : CellCertificate := {
  arc := arc094
  norm := norm0605
  time := time0605
  geometry := ⟨(3/5),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0605_valid : cell0605.Valid where
  arc := arc094_valid
  norm := norm0605_valid
  time := time0605_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0606 : CellCertificate := {
  arc := arc095
  norm := norm0606
  time := time0606
  geometry := ⟨(121/200),(799851/1000000),(953241/1000000),(422401/500000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0606_valid : cell0606.Valid where
  arc := arc095_valid
  norm := norm0606_valid
  time := time0606_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0607 : CellCertificate := {
  arc := arc097
  norm := norm0607
  time := time0607
  geometry := ⟨(61/100),(799851/1000000),(953241/1000000),(422401/500000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0607_valid : cell0607.Valid where
  arc := arc097_valid
  norm := norm0607_valid
  time := time0607_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0608 : CellCertificate := {
  arc := arc098
  norm := norm0608
  time := time0608
  geometry := ⟨(31/50),(799851/1000000),(953241/1000000),(422401/500000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0608_valid : cell0608.Valid where
  arc := arc098_valid
  norm := norm0608_valid
  time := time0608_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0609 : CellCertificate := {
  arc := arc100
  norm := norm0609
  time := time0609
  geometry := ⟨(63/100),(799851/1000000),(953241/1000000),(422401/500000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0609_valid : cell0609.Valid where
  arc := arc100_valid
  norm := norm0609_valid
  time := time0609_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

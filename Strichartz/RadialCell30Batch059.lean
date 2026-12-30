module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch059
import all Strichartz.RadialEndpoint30NormBatch059
public import Strichartz.RadialAssembly30TimeBatch059
import all Strichartz.RadialAssembly30TimeBatch059

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0590 : CellCertificate := {
  arc := arc075
  norm := norm0590
  time := time0590
  geometry := ⟨(13867/25000),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0590_valid : cell0590.Valid where
  arc := arc075_valid
  norm := norm0590_valid
  time := time0590_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0591 : CellCertificate := {
  arc := arc077
  norm := norm0591
  time := time0591
  geometry := ⟨(89/160),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0591_valid : cell0591.Valid where
  arc := arc077_valid
  norm := norm0591_valid
  time := time0591_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0592 : CellCertificate := {
  arc := arc078
  norm := norm0592
  time := time0592
  geometry := ⟨(55937/100000),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0592_valid : cell0592.Valid where
  arc := arc078_valid
  norm := norm0592_valid
  time := time0592_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0593 : CellCertificate := {
  arc := arc080
  norm := norm0593
  time := time0593
  geometry := ⟨(9/16),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0593_valid : cell0593.Valid where
  arc := arc080_valid
  norm := norm0593_valid
  time := time0593_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0594 : CellCertificate := {
  arc := arc082
  norm := norm0594
  time := time0594
  geometry := ⟨(28281/50000),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0594_valid : cell0594.Valid where
  arc := arc082_valid
  norm := norm0594_valid
  time := time0594_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0595 : CellCertificate := {
  arc := arc084
  norm := norm0595
  time := time0595
  geometry := ⟨(91/160),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0595_valid : cell0595.Valid where
  arc := arc084_valid
  norm := norm0595_valid
  time := time0595_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0596 : CellCertificate := {
  arc := arc085
  norm := norm0596
  time := time0596
  geometry := ⟨(57187/100000),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0596_valid : cell0596.Valid where
  arc := arc085_valid
  norm := norm0596_valid
  time := time0596_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0597 : CellCertificate := {
  arc := arc086
  norm := norm0597
  time := time0597
  geometry := ⟨(23/40),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0597_valid : cell0597.Valid where
  arc := arc086_valid
  norm := norm0597_valid
  time := time0597_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0598 : CellCertificate := {
  arc := arc087
  norm := norm0598
  time := time0598
  geometry := ⟨(14453/25000),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0598_valid : cell0598.Valid where
  arc := arc087_valid
  norm := norm0598_valid
  time := time0598_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0599 : CellCertificate := {
  arc := arc088
  norm := norm0599
  time := time0599
  geometry := ⟨(93/160),(768207/1000000),(191567/200000),(169879/200000)⟩
  tangent := ⟨111531,21746,117514⟩
}
theorem cell0599_valid : cell0599.Valid where
  arc := arc088_valid
  norm := norm0599_valid
  time := time0599_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

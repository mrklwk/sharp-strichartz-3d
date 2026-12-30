module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch079
import all Strichartz.RadialEndpoint30NormBatch079
public import Strichartz.RadialAssembly30TimeBatch079
import all Strichartz.RadialAssembly30TimeBatch079

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0790 : CellCertificate := {
  arc := arc023
  norm := norm0790
  time := time0790
  geometry := ⟨(99/200),(681093/1000000),(960341/1000000),(868373/1000000)⟩
  tangent := ⟨122166,26558,110805⟩
}
theorem cell0790_valid : cell0790.Valid where
  arc := arc023_valid
  norm := norm0790_valid
  time := time0790_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0791 : CellCertificate := {
  arc := arc025
  norm := norm0791
  time := time0791
  geometry := ⟨(199/400),(681093/1000000),(960341/1000000),(868373/1000000)⟩
  tangent := ⟨122166,26558,110805⟩
}
theorem cell0791_valid : cell0791.Valid where
  arc := arc025_valid
  norm := norm0791_valid
  time := time0791_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0792 : CellCertificate := {
  arc := arc026
  norm := norm0792
  time := time0792
  geometry := ⟨(1/2),(681093/1000000),(960341/1000000),(868373/1000000)⟩
  tangent := ⟨122166,26558,110805⟩
}
theorem cell0792_valid : cell0792.Valid where
  arc := arc026_valid
  norm := norm0792_valid
  time := time0792_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0793 : CellCertificate := {
  arc := arc027
  norm := norm0793
  time := time0793
  geometry := ⟨(6289/12500),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0793_valid : cell0793.Valid where
  arc := arc027_valid
  norm := norm0793_valid
  time := time0793_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0794 : CellCertificate := {
  arc := arc029
  norm := norm0794
  time := time0794
  geometry := ⟨(81/160),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0794_valid : cell0794.Valid where
  arc := arc029_valid
  norm := norm0794_valid
  time := time0794_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0795 : CellCertificate := {
  arc := arc031
  norm := norm0795
  time := time0795
  geometry := ⟨(50937/100000),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0795_valid : cell0795.Valid where
  arc := arc031_valid
  norm := norm0795_valid
  time := time0795_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0796 : CellCertificate := {
  arc := arc033
  norm := norm0796
  time := time0796
  geometry := ⟨(41/80),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0796_valid : cell0796.Valid where
  arc := arc033_valid
  norm := norm0796_valid
  time := time0796_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0797 : CellCertificate := {
  arc := arc035
  norm := norm0797
  time := time0797
  geometry := ⟨(25781/50000),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0797_valid : cell0797.Valid where
  arc := arc035_valid
  norm := norm0797_valid
  time := time0797_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0798 : CellCertificate := {
  arc := arc036
  norm := norm0798
  time := time0798
  geometry := ⟨(83/160),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0798_valid : cell0798.Valid where
  arc := arc036_valid
  norm := norm0798_valid
  time := time0798_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0799 : CellCertificate := {
  arc := arc037
  norm := norm0799
  time := time0799
  geometry := ⟨(52187/100000),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0799_valid : cell0799.Valid where
  arc := arc037_valid
  norm := norm0799_valid
  time := time0799_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

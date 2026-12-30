module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch179
import all Strichartz.RadialEndpoint30NormBatch179
public import Strichartz.RadialAssembly30TimeBatch179
import all Strichartz.RadialAssembly30TimeBatch179

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1790 : CellCertificate := {
  arc := arc035
  norm := norm1790
  time := time1790
  geometry := ⟨(83/160),(768551/1000000),(238629/250000),(2767/3125)⟩
  tangent := ⟨149539,40232,96950⟩
}
theorem cell1790_valid : cell1790.Valid where
  arc := arc035_valid
  norm := norm1790_valid
  time := time1790_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1791 : CellCertificate := {
  arc := arc037
  norm := norm1791
  time := time1791
  geometry := ⟨(21/40),(768551/1000000),(238629/250000),(2767/3125)⟩
  tangent := ⟨149539,40232,96950⟩
}
theorem cell1791_valid : cell1791.Valid where
  arc := arc037_valid
  norm := norm1791_valid
  time := time1791_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1792 : CellCertificate := {
  arc := arc039
  norm := norm1792
  time := time1792
  geometry := ⟨(17/32),(768551/1000000),(238629/250000),(2767/3125)⟩
  tangent := ⟨149539,40232,96950⟩
}
theorem cell1792_valid : cell1792.Valid where
  arc := arc039_valid
  norm := norm1792_valid
  time := time1792_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1793 : CellCertificate := {
  arc := arc043
  norm := norm1793
  time := time1793
  geometry := ⟨(43/80),(768551/1000000),(238629/250000),(2767/3125)⟩
  tangent := ⟨149539,40232,96950⟩
}
theorem cell1793_valid : cell1793.Valid where
  arc := arc043_valid
  norm := norm1793_valid
  time := time1793_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1794 : CellCertificate := {
  arc := arc047
  norm := norm1794
  time := time1794
  geometry := ⟨(87/160),(768551/1000000),(238629/250000),(2767/3125)⟩
  tangent := ⟨149539,40232,96950⟩
}
theorem cell1794_valid : cell1794.Valid where
  arc := arc047_valid
  norm := norm1794_valid
  time := time1794_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1795 : CellCertificate := {
  arc := arc053
  norm := norm1795
  time := time1795
  geometry := ⟨(54687/100000),(768551/1000000),(238629/250000),(2767/3125)⟩
  tangent := ⟨149539,40232,96950⟩
}
theorem cell1795_valid : cell1795.Valid where
  arc := arc053_valid
  norm := norm1795_valid
  time := time1795_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1796 : CellCertificate := {
  arc := arc059
  norm := norm1796
  time := time1796
  geometry := ⟨(11/20),(768551/1000000),(238629/250000),(2767/3125)⟩
  tangent := ⟨149539,40232,96950⟩
}
theorem cell1796_valid : cell1796.Valid where
  arc := arc059_valid
  norm := norm1796_valid
  time := time1796_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1797 : CellCertificate := {
  arc := arc069
  norm := norm1797
  time := time1797
  geometry := ⟨(89/160),(792547/1000000),(950771/1000000),(882219/1000000)⟩
  tangent := ⟨150140,40548,96689⟩
}
theorem cell1797_valid : cell1797.Valid where
  arc := arc069_valid
  norm := norm1797_valid
  time := time1797_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1798 : CellCertificate := {
  arc := arc078
  norm := norm1798
  time := time1798
  geometry := ⟨(9/16),(792547/1000000),(950771/1000000),(882219/1000000)⟩
  tangent := ⟨150140,40548,96689⟩
}
theorem cell1798_valid : cell1798.Valid where
  arc := arc078_valid
  norm := norm1798_valid
  time := time1798_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1799 : CellCertificate := {
  arc := arc082
  norm := norm1799
  time := time1799
  geometry := ⟨(23/40),(792547/1000000),(950771/1000000),(882219/1000000)⟩
  tangent := ⟨150140,40548,96689⟩
}
theorem cell1799_valid : cell1799.Valid where
  arc := arc082_valid
  norm := norm1799_valid
  time := time1799_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

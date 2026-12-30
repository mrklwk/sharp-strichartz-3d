module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch204
import all Strichartz.RadialEndpoint30NormBatch204
public import Strichartz.RadialAssembly30TimeBatch204
import all Strichartz.RadialAssembly30TimeBatch204

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2040 : CellCertificate := {
  arc := arc102
  norm := norm2040
  time := time2040
  geometry := ⟨(17/25),(160703/200000),(191213/200000),(428789/500000)⟩
  tangent := ⟨148943,39920,97209⟩
}
theorem cell2040_valid : cell2040.Valid where
  arc := arc102_valid
  norm := norm2040_valid
  time := time2040_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2041 : CellCertificate := {
  arc := arc105
  norm := norm2041
  time := time2041
  geometry := ⟨(4/5),(855703/1000000),(946201/1000000),(856837/1000000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell2041_valid : cell2041.Valid where
  arc := arc105_valid
  norm := norm2041_valid
  time := time2041_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2042 : CellCertificate := {
  arc := arc107
  norm := norm2042
  time := time2042
  geometry := ⟨1,(69/100),(93129/100000),(26947/31250)⟩
  tangent := ⟨149818,40379,96828⟩
}
theorem cell2042_valid : cell2042.Valid where
  arc := arc107_valid
  norm := norm2042_valid
  time := time2042_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2043 : CellCertificate := {
  arc := arc000
  norm := norm2043
  time := time2043
  geometry := ⟨(41/200),(271277/500000),(193589/200000),(867837/1000000)⟩
  tangent := ⟨137662,34110,102453⟩
}
theorem cell2043_valid : cell2043.Valid where
  arc := arc000_valid
  norm := norm2043_valid
  time := time2043_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2044 : CellCertificate := {
  arc := arc004
  norm := norm2044
  time := time2044
  geometry := ⟨(123/400),(271277/500000),(193589/200000),(867837/1000000)⟩
  tangent := ⟨137662,34110,102453⟩
}
theorem cell2044_valid : cell2044.Valid where
  arc := arc004_valid
  norm := norm2044_valid
  time := time2044_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2045 : CellCertificate := {
  arc := arc005
  norm := norm2045
  time := time2045
  geometry := ⟨(287/800),(271277/500000),(193589/200000),(867837/1000000)⟩
  tangent := ⟨137662,34110,102453⟩
}
theorem cell2045_valid : cell2045.Valid where
  arc := arc005_valid
  norm := norm2045_valid
  time := time2045_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2046 : CellCertificate := {
  arc := arc006
  norm := norm2046
  time := time2046
  geometry := ⟨(38437/100000),(271277/500000),(193589/200000),(867837/1000000)⟩
  tangent := ⟨137662,34110,102453⟩
}
theorem cell2046_valid : cell2046.Valid where
  arc := arc006_valid
  norm := norm2046_valid
  time := time2046_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2047 : CellCertificate := {
  arc := arc007
  norm := norm2047
  time := time2047
  geometry := ⟨(41/100),(271277/500000),(193589/200000),(867837/1000000)⟩
  tangent := ⟨137662,34110,102453⟩
}
theorem cell2047_valid : cell2047.Valid where
  arc := arc007_valid
  norm := norm2047_valid
  time := time2047_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2048 : CellCertificate := {
  arc := arc009
  norm := norm2048
  time := time2048
  geometry := ⟨(169/400),(32839/50000),(967711/1000000),(877199/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2048_valid : cell2048.Valid where
  arc := arc009_valid
  norm := norm2048_valid
  time := time2048_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2049 : CellCertificate := {
  arc := arc010
  norm := norm2049
  time := time2049
  geometry := ⟨(87/200),(32839/50000),(967711/1000000),(877199/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2049_valid : cell2049.Valid where
  arc := arc010_valid
  norm := norm2049_valid
  time := time2049_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

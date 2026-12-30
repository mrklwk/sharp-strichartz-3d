module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch212
import all Strichartz.RadialEndpoint30NormBatch212
public import Strichartz.RadialAssembly30TimeBatch212
import all Strichartz.RadialAssembly30TimeBatch212

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2120 : CellCertificate := {
  arc := arc053
  norm := norm2120
  time := time2120
  geometry := ⟨(54687/100000),(148359/200000),(15131/15625),(428933/500000)⟩
  tangent := ⟨147790,39317,97717⟩
}
theorem cell2120_valid : cell2120.Valid where
  arc := arc053_valid
  norm := norm2120_valid
  time := time2120_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2121 : CellCertificate := {
  arc := arc059
  norm := norm2121
  time := time2121
  geometry := ⟨(11/20),(148359/200000),(15131/15625),(428933/500000)⟩
  tangent := ⟨147790,39317,97717⟩
}
theorem cell2121_valid : cell2121.Valid where
  arc := arc059_valid
  norm := norm2121_valid
  time := time2121_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2122 : CellCertificate := {
  arc := arc069
  norm := norm2122
  time := time2122
  geometry := ⟨(89/160),(766807/1000000),(120613/125000),(426693/500000)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2122_valid : cell2122.Valid where
  arc := arc069_valid
  norm := norm2122_valid
  time := time2122_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2123 : CellCertificate := {
  arc := arc078
  norm := norm2123
  time := time2123
  geometry := ⟨(9/16),(766807/1000000),(120613/125000),(426693/500000)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2123_valid : cell2123.Valid where
  arc := arc078_valid
  norm := norm2123_valid
  time := time2123_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2124 : CellCertificate := {
  arc := arc082
  norm := norm2124
  time := time2124
  geometry := ⟨(23/40),(766807/1000000),(120613/125000),(426693/500000)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2124_valid : cell2124.Valid where
  arc := arc082_valid
  norm := norm2124_valid
  time := time2124_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2125 : CellCertificate := {
  arc := arc087
  norm := norm2125
  time := time2125
  geometry := ⟨(47/80),(766807/1000000),(120613/125000),(426693/500000)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2125_valid : cell2125.Valid where
  arc := arc087_valid
  norm := norm2125_valid
  time := time2125_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2126 : CellCertificate := {
  arc := arc091
  norm := norm2126
  time := time2126
  geometry := ⟨(3/5),(766807/1000000),(120613/125000),(426693/500000)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell2126_valid : cell2126.Valid where
  arc := arc091_valid
  norm := norm2126_valid
  time := time2126_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2127 : CellCertificate := {
  arc := arc095
  norm := norm2127
  time := time2127
  geometry := ⟨(31/50),(800381/1000000),(959509/1000000),(212501/250000)⟩
  tangent := ⟨148357,39613,97467⟩
}
theorem cell2127_valid : cell2127.Valid where
  arc := arc095_valid
  norm := norm2127_valid
  time := time2127_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2128 : CellCertificate := {
  arc := arc100
  norm := norm2128
  time := time2128
  geometry := ⟨(16/25),(800381/1000000),(959509/1000000),(212501/250000)⟩
  tangent := ⟨148357,39613,97467⟩
}
theorem cell2128_valid : cell2128.Valid where
  arc := arc100_valid
  norm := norm2128_valid
  time := time2128_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2129 : CellCertificate := {
  arc := arc102
  norm := norm2129
  time := time2129
  geometry := ⟨(17/25),(800381/1000000),(959509/1000000),(212501/250000)⟩
  tangent := ⟨148357,39613,97467⟩
}
theorem cell2129_valid : cell2129.Valid where
  arc := arc102_valid
  norm := norm2129_valid
  time := time2129_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

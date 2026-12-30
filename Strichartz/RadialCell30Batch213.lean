module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch213
import all Strichartz.RadialEndpoint30NormBatch213
public import Strichartz.RadialAssembly30TimeBatch213
import all Strichartz.RadialAssembly30TimeBatch213

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2130 : CellCertificate := {
  arc := arc105
  norm := norm2130
  time := time2130
  geometry := ⟨(4/5),(107221/125000),(949717/1000000),(849309/1000000)⟩
  tangent := ⟨148740,39814,97298⟩
}
theorem cell2130_valid : cell2130.Valid where
  arc := arc105_valid
  norm := norm2130_valid
  time := time2130_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2131 : CellCertificate := {
  arc := arc107
  norm := norm2131
  time := time2131
  geometry := ⟨1,(69/100),(935129/1000000),(85499/100000)⟩
  tangent := ⟨149214,40062,97091⟩
}
theorem cell2131_valid : cell2131.Valid where
  arc := arc107_valid
  norm := norm2131_valid
  time := time2131_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2132 : CellCertificate := {
  arc := arc000
  norm := norm2132
  time := time2132
  geometry := ⟨(41/200),(545439/1000000),(967727/1000000),(871203/1000000)⟩
  tangent := ⟨139699,35142,101460⟩
}
theorem cell2132_valid : cell2132.Valid where
  arc := arc000_valid
  norm := norm2132_valid
  time := time2132_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2133 : CellCertificate := {
  arc := arc004
  norm := norm2133
  time := time2133
  geometry := ⟨(123/400),(545439/1000000),(967727/1000000),(871203/1000000)⟩
  tangent := ⟨139699,35142,101460⟩
}
theorem cell2133_valid : cell2133.Valid where
  arc := arc004_valid
  norm := norm2133_valid
  time := time2133_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2134 : CellCertificate := {
  arc := arc005
  norm := norm2134
  time := time2134
  geometry := ⟨(287/800),(545439/1000000),(967727/1000000),(871203/1000000)⟩
  tangent := ⟨139699,35142,101460⟩
}
theorem cell2134_valid : cell2134.Valid where
  arc := arc005_valid
  norm := norm2134_valid
  time := time2134_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2135 : CellCertificate := {
  arc := arc006
  norm := norm2135
  time := time2135
  geometry := ⟨(38437/100000),(545439/1000000),(967727/1000000),(871203/1000000)⟩
  tangent := ⟨139699,35142,101460⟩
}
theorem cell2135_valid : cell2135.Valid where
  arc := arc006_valid
  norm := norm2135_valid
  time := time2135_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2136 : CellCertificate := {
  arc := arc007
  norm := norm2136
  time := time2136
  geometry := ⟨(41/100),(545439/1000000),(967727/1000000),(871203/1000000)⟩
  tangent := ⟨139699,35142,101460⟩
}
theorem cell2136_valid : cell2136.Valid where
  arc := arc007_valid
  norm := norm2136_valid
  time := time2136_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2137 : CellCertificate := {
  arc := arc009
  norm := norm2137
  time := time2137
  geometry := ⟨(169/400),(327987/500000),(485969/500000),(434497/500000)⟩
  tangent := ⟨146002,38385,98517⟩
}
theorem cell2137_valid : cell2137.Valid where
  arc := arc009_valid
  norm := norm2137_valid
  time := time2137_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2138 : CellCertificate := {
  arc := arc010
  norm := norm2138
  time := time2138
  geometry := ⟨(87/200),(327987/500000),(485969/500000),(434497/500000)⟩
  tangent := ⟨146002,38385,98517⟩
}
theorem cell2138_valid : cell2138.Valid where
  arc := arc010_valid
  norm := norm2138_valid
  time := time2138_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2139 : CellCertificate := {
  arc := arc012
  norm := norm2139
  time := time2139
  geometry := ⟨(353/800),(327987/500000),(485969/500000),(434497/500000)⟩
  tangent := ⟨146002,38385,98517⟩
}
theorem cell2139_valid : cell2139.Valid where
  arc := arc012_valid
  norm := norm2139_valid
  time := time2139_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

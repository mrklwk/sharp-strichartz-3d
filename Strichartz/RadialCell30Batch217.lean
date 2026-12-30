module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch217
import all Strichartz.RadialEndpoint30NormBatch217
public import Strichartz.RadialAssembly30TimeBatch217
import all Strichartz.RadialAssembly30TimeBatch217

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2170 : CellCertificate := {
  arc := arc100
  norm := norm2170
  time := time2170
  geometry := ⟨(16/25),(799253/1000000),(96117/100000),(846117/1000000)⟩
  tangent := ⟨148120,39489,97572⟩
}
theorem cell2170_valid : cell2170.Valid where
  arc := arc100_valid
  norm := norm2170_valid
  time := time2170_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2171 : CellCertificate := {
  arc := arc102
  norm := norm2171
  time := time2171
  geometry := ⟨(17/25),(799253/1000000),(96117/100000),(846117/1000000)⟩
  tangent := ⟨148120,39489,97572⟩
}
theorem cell2171_valid : cell2171.Valid where
  arc := arc102_valid
  norm := norm2171_valid
  time := time2171_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2172 : CellCertificate := {
  arc := arc105
  norm := norm2172
  time := time2172
  geometry := ⟨(4/5),(171917/200000),(237861/250000),(845491/1000000)⟩
  tangent := ⟨148349,39609,97470⟩
}
theorem cell2172_valid : cell2172.Valid where
  arc := arc105_valid
  norm := norm2172_valid
  time := time2172_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2173 : CellCertificate := {
  arc := arc107
  norm := norm2173
  time := time2173
  geometry := ⟨1,(69/100),(187401/200000),(53203/62500)⟩
  tangent := ⟨148944,39920,97210⟩
}
theorem cell2173_valid : cell2173.Valid where
  arc := arc107_valid
  norm := norm2173_valid
  time := time2173_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2174 : CellCertificate := {
  arc := arc000
  norm := norm2174
  time := time2174
  geometry := ⟨(41/200),(546991/1000000),(19349/20000),(174587/200000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell2174_valid : cell2174.Valid where
  arc := arc000_valid
  norm := norm2174_valid
  time := time2174_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2175 : CellCertificate := {
  arc := arc004
  norm := norm2175
  time := time2175
  geometry := ⟨(123/400),(546991/1000000),(19349/20000),(174587/200000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell2175_valid : cell2175.Valid where
  arc := arc004_valid
  norm := norm2175_valid
  time := time2175_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2176 : CellCertificate := {
  arc := arc005
  norm := norm2176
  time := time2176
  geometry := ⟨(287/800),(546991/1000000),(19349/20000),(174587/200000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell2176_valid : cell2176.Valid where
  arc := arc005_valid
  norm := norm2176_valid
  time := time2176_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2177 : CellCertificate := {
  arc := arc006
  norm := norm2177
  time := time2177
  geometry := ⟨(38437/100000),(546991/1000000),(19349/20000),(174587/200000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell2177_valid : cell2177.Valid where
  arc := arc006_valid
  norm := norm2177_valid
  time := time2177_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2178 : CellCertificate := {
  arc := arc007
  norm := norm2178
  time := time2178
  geometry := ⟨(41/100),(546991/1000000),(19349/20000),(174587/200000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell2178_valid : cell2178.Valid where
  arc := arc007_valid
  norm := norm2178_valid
  time := time2178_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2179 : CellCertificate := {
  arc := arc009
  norm := norm2179
  time := time2179
  geometry := ⟨(169/400),(6549/10000),(973979/1000000),(172967/200000)⟩
  tangent := ⟨145444,38096,98768⟩
}
theorem cell2179_valid : cell2179.Valid where
  arc := arc009_valid
  norm := norm2179_valid
  time := time2179_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

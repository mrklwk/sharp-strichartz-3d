module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch221
import all Strichartz.RadialEndpoint30NormBatch221
public import Strichartz.RadialAssembly30TimeBatch221
import all Strichartz.RadialAssembly30TimeBatch221

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2210 : CellCertificate := {
  arc := arc095
  norm := norm2210
  time := time2210
  geometry := ⟨(16/25),(798507/1000000),(481403/500000),(842193/1000000)⟩
  tangent := ⟨147756,39299,97732⟩
}
theorem cell2210_valid : cell2210.Valid where
  arc := arc095_valid
  norm := norm2210_valid
  time := time2210_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2211 : CellCertificate := {
  arc := arc102
  norm := norm2211
  time := time2211
  geometry := ⟨(17/25),(798507/1000000),(481403/500000),(842193/1000000)⟩
  tangent := ⟨147756,39299,97732⟩
}
theorem cell2211_valid : cell2211.Valid where
  arc := arc102_valid
  norm := norm2211_valid
  time := time2211_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2212 : CellCertificate := {
  arc := arc105
  norm := norm2212
  time := time2212
  geometry := ⟨(4/5),(861683/1000000),(953157/1000000),(84159/100000)⟩
  tangent := ⟨147760,39301,97731⟩
}
theorem cell2212_valid : cell2212.Valid where
  arc := arc105_valid
  norm := norm2212_valid
  time := time2212_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2213 : CellCertificate := {
  arc := arc107
  norm := norm2213
  time := time2213
  geometry := ⟨1,(69/100),(469443/500000),(847467/1000000)⟩
  tangent := ⟨148391,39631,97452⟩
}
theorem cell2213_valid : cell2213.Valid where
  arc := arc107_valid
  norm := norm2213_valid
  time := time2213_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2214 : CellCertificate := {
  arc := arc000
  norm := norm2214
  time := time2214
  geometry := ⟨(41/200),(274387/500000),(967261/1000000),(437211/500000)⟩
  tangent := ⟨140163,35380,101234⟩
}
theorem cell2214_valid : cell2214.Valid where
  arc := arc000_valid
  norm := norm2214_valid
  time := time2214_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2215 : CellCertificate := {
  arc := arc004
  norm := norm2215
  time := time2215
  geometry := ⟨(123/400),(274387/500000),(967261/1000000),(437211/500000)⟩
  tangent := ⟨140163,35380,101234⟩
}
theorem cell2215_valid : cell2215.Valid where
  arc := arc004_valid
  norm := norm2215_valid
  time := time2215_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2216 : CellCertificate := {
  arc := arc005
  norm := norm2216
  time := time2216
  geometry := ⟨(287/800),(274387/500000),(967261/1000000),(437211/500000)⟩
  tangent := ⟨140163,35380,101234⟩
}
theorem cell2216_valid : cell2216.Valid where
  arc := arc005_valid
  norm := norm2216_valid
  time := time2216_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2217 : CellCertificate := {
  arc := arc006
  norm := norm2217
  time := time2217
  geometry := ⟨(38437/100000),(274387/500000),(967261/1000000),(437211/500000)⟩
  tangent := ⟨140163,35380,101234⟩
}
theorem cell2217_valid : cell2217.Valid where
  arc := arc006_valid
  norm := norm2217_valid
  time := time2217_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2218 : CellCertificate := {
  arc := arc007
  norm := norm2218
  time := time2218
  geometry := ⟨(41/100),(274387/500000),(967261/1000000),(437211/500000)⟩
  tangent := ⟨140163,35380,101234⟩
}
theorem cell2218_valid : cell2218.Valid where
  arc := arc007_valid
  norm := norm2218_valid
  time := time2218_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2219 : CellCertificate := {
  arc := arc009
  norm := norm2219
  time := time2219
  geometry := ⟨(169/400),(654073/1000000),(487981/500000),(860617/1000000)⟩
  tangent := ⟨145267,38004,98849⟩
}
theorem cell2219_valid : cell2219.Valid where
  arc := arc009_valid
  norm := norm2219_valid
  time := time2219_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

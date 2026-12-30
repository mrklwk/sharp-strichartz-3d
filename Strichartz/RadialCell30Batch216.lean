module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch216
import all Strichartz.RadialEndpoint30NormBatch216
public import Strichartz.RadialAssembly30TimeBatch216
import all Strichartz.RadialAssembly30TimeBatch216

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2160 : CellCertificate := {
  arc := arc039
  norm := norm2160
  time := time2160
  geometry := ⟨(17/32),(738707/1000000),(970079/1000000),(34161/40000)⟩
  tangent := ⟨147480,39155,97855⟩
}
theorem cell2160_valid : cell2160.Valid where
  arc := arc039_valid
  norm := norm2160_valid
  time := time2160_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2161 : CellCertificate := {
  arc := arc043
  norm := norm2161
  time := time2161
  geometry := ⟨(43/80),(738707/1000000),(970079/1000000),(34161/40000)⟩
  tangent := ⟨147480,39155,97855⟩
}
theorem cell2161_valid : cell2161.Valid where
  arc := arc043_valid
  norm := norm2161_valid
  time := time2161_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2162 : CellCertificate := {
  arc := arc047
  norm := norm2162
  time := time2162
  geometry := ⟨(87/160),(738707/1000000),(970079/1000000),(34161/40000)⟩
  tangent := ⟨147480,39155,97855⟩
}
theorem cell2162_valid : cell2162.Valid where
  arc := arc047_valid
  norm := norm2162_valid
  time := time2162_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2163 : CellCertificate := {
  arc := arc053
  norm := norm2163
  time := time2163
  geometry := ⟨(11/20),(738707/1000000),(970079/1000000),(34161/40000)⟩
  tangent := ⟨147480,39155,97855⟩
}
theorem cell2163_valid : cell2163.Valid where
  arc := arc053_valid
  norm := norm2163_valid
  time := time2163_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2164 : CellCertificate := {
  arc := arc069
  norm := norm2164
  time := time2164
  geometry := ⟨(89/160),(764339/1000000),(966599/1000000),(10619/12500)⟩
  tangent := ⟨147786,39315,97718⟩
}
theorem cell2164_valid : cell2164.Valid where
  arc := arc069_valid
  norm := norm2164_valid
  time := time2164_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2165 : CellCertificate := {
  arc := arc078
  norm := norm2165
  time := time2165
  geometry := ⟨(9/16),(764339/1000000),(966599/1000000),(10619/12500)⟩
  tangent := ⟨147786,39315,97718⟩
}
theorem cell2165_valid : cell2165.Valid where
  arc := arc078_valid
  norm := norm2165_valid
  time := time2165_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2166 : CellCertificate := {
  arc := arc082
  norm := norm2166
  time := time2166
  geometry := ⟨(23/40),(764339/1000000),(966599/1000000),(10619/12500)⟩
  tangent := ⟨147786,39315,97718⟩
}
theorem cell2166_valid : cell2166.Valid where
  arc := arc082_valid
  norm := norm2166_valid
  time := time2166_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2167 : CellCertificate := {
  arc := arc087
  norm := norm2167
  time := time2167
  geometry := ⟨(47/80),(764339/1000000),(966599/1000000),(10619/12500)⟩
  tangent := ⟨147786,39315,97718⟩
}
theorem cell2167_valid : cell2167.Valid where
  arc := arc087_valid
  norm := norm2167_valid
  time := time2167_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2168 : CellCertificate := {
  arc := arc091
  norm := norm2168
  time := time2168
  geometry := ⟨(3/5),(764339/1000000),(966599/1000000),(10619/12500)⟩
  tangent := ⟨147786,39315,97718⟩
}
theorem cell2168_valid : cell2168.Valid where
  arc := arc091_valid
  norm := norm2168_valid
  time := time2168_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2169 : CellCertificate := {
  arc := arc095
  norm := norm2169
  time := time2169
  geometry := ⟨(31/50),(799253/1000000),(96117/100000),(846117/1000000)⟩
  tangent := ⟨148120,39489,97572⟩
}
theorem cell2169_valid : cell2169.Valid where
  arc := arc095_valid
  norm := norm2169_valid
  time := time2169_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

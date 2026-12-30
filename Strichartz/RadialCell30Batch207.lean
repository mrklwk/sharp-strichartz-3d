module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch207
import all Strichartz.RadialEndpoint30NormBatch207
public import Strichartz.RadialAssembly30TimeBatch207
import all Strichartz.RadialAssembly30TimeBatch207

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2070 : CellCertificate := {
  arc := arc036
  norm := norm2070
  time := time2070
  geometry := ⟨(83/160),(744991/1000000),(48331/50000),(861717/1000000)⟩
  tangent := ⟨148319,39593,97484⟩
}
theorem cell2070_valid : cell2070.Valid where
  arc := arc036_valid
  norm := norm2070_valid
  time := time2070_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2071 : CellCertificate := {
  arc := arc037
  norm := norm2071
  time := time2071
  geometry := ⟨(21/40),(744991/1000000),(48331/50000),(861717/1000000)⟩
  tangent := ⟨148319,39593,97484⟩
}
theorem cell2071_valid : cell2071.Valid where
  arc := arc037_valid
  norm := norm2071_valid
  time := time2071_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2072 : CellCertificate := {
  arc := arc039
  norm := norm2072
  time := time2072
  geometry := ⟨(17/32),(744991/1000000),(48331/50000),(861717/1000000)⟩
  tangent := ⟨148319,39593,97484⟩
}
theorem cell2072_valid : cell2072.Valid where
  arc := arc039_valid
  norm := norm2072_valid
  time := time2072_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2073 : CellCertificate := {
  arc := arc043
  norm := norm2073
  time := time2073
  geometry := ⟨(43/80),(744991/1000000),(48331/50000),(861717/1000000)⟩
  tangent := ⟨148319,39593,97484⟩
}
theorem cell2073_valid : cell2073.Valid where
  arc := arc043_valid
  norm := norm2073_valid
  time := time2073_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2074 : CellCertificate := {
  arc := arc047
  norm := norm2074
  time := time2074
  geometry := ⟨(27031/50000),(744991/1000000),(48331/50000),(861717/1000000)⟩
  tangent := ⟨148319,39593,97484⟩
}
theorem cell2074_valid : cell2074.Valid where
  arc := arc047_valid
  norm := norm2074_valid
  time := time2074_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2075 : CellCertificate := {
  arc := arc049
  norm := norm2075
  time := time2075
  geometry := ⟨(87/160),(744991/1000000),(48331/50000),(861717/1000000)⟩
  tangent := ⟨148319,39593,97484⟩
}
theorem cell2075_valid : cell2075.Valid where
  arc := arc049_valid
  norm := norm2075_valid
  time := time2075_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2076 : CellCertificate := {
  arc := arc053
  norm := norm2076
  time := time2076
  geometry := ⟨(54687/100000),(744991/1000000),(48331/50000),(861717/1000000)⟩
  tangent := ⟨148319,39593,97484⟩
}
theorem cell2076_valid : cell2076.Valid where
  arc := arc053_valid
  norm := norm2076_valid
  time := time2076_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2077 : CellCertificate := {
  arc := arc059
  norm := norm2077
  time := time2077
  geometry := ⟨(11/20),(744991/1000000),(48331/50000),(861717/1000000)⟩
  tangent := ⟨148319,39593,97484⟩
}
theorem cell2077_valid : cell2077.Valid where
  arc := arc059_valid
  norm := norm2077_valid
  time := time2077_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2078 : CellCertificate := {
  arc := arc069
  norm := norm2078
  time := time2078
  geometry := ⟨(89/160),(769343/1000000),(963207/1000000),(428599/500000)⟩
  tangent := ⟨148438,39655,97432⟩
}
theorem cell2078_valid : cell2078.Valid where
  arc := arc069_valid
  norm := norm2078_valid
  time := time2078_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2079 : CellCertificate := {
  arc := arc078
  norm := norm2079
  time := time2079
  geometry := ⟨(9/16),(769343/1000000),(963207/1000000),(428599/500000)⟩
  tangent := ⟨148438,39655,97432⟩
}
theorem cell2079_valid : cell2079.Valid where
  arc := arc078_valid
  norm := norm2079_valid
  time := time2079_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

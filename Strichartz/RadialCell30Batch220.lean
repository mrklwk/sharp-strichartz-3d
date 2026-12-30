module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch220
import all Strichartz.RadialEndpoint30NormBatch220
public import Strichartz.RadialAssembly30TimeBatch220
import all Strichartz.RadialAssembly30TimeBatch220

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2200 : CellCertificate := {
  arc := arc035
  norm := norm2200
  time := time2200
  geometry := ⟨(83/160),(367763/500000),(97179/100000),(21247/25000)⟩
  tangent := ⟨147186,39001,97986⟩
}
theorem cell2200_valid : cell2200.Valid where
  arc := arc035_valid
  norm := norm2200_valid
  time := time2200_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2201 : CellCertificate := {
  arc := arc037
  norm := norm2201
  time := time2201
  geometry := ⟨(21/40),(367763/500000),(97179/100000),(21247/25000)⟩
  tangent := ⟨147186,39001,97986⟩
}
theorem cell2201_valid : cell2201.Valid where
  arc := arc037_valid
  norm := norm2201_valid
  time := time2201_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2202 : CellCertificate := {
  arc := arc039
  norm := norm2202
  time := time2202
  geometry := ⟨(17/32),(367763/500000),(97179/100000),(21247/25000)⟩
  tangent := ⟨147186,39001,97986⟩
}
theorem cell2202_valid : cell2202.Valid where
  arc := arc039_valid
  norm := norm2202_valid
  time := time2202_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2203 : CellCertificate := {
  arc := arc043
  norm := norm2203
  time := time2203
  geometry := ⟨(43/80),(367763/500000),(97179/100000),(21247/25000)⟩
  tangent := ⟨147186,39001,97986⟩
}
theorem cell2203_valid : cell2203.Valid where
  arc := arc043_valid
  norm := norm2203_valid
  time := time2203_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2204 : CellCertificate := {
  arc := arc047
  norm := norm2204
  time := time2204
  geometry := ⟨(87/160),(367763/500000),(97179/100000),(21247/25000)⟩
  tangent := ⟨147186,39001,97986⟩
}
theorem cell2204_valid : cell2204.Valid where
  arc := arc047_valid
  norm := norm2204_valid
  time := time2204_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2205 : CellCertificate := {
  arc := arc053
  norm := norm2205
  time := time2205
  geometry := ⟨(11/20),(367763/500000),(97179/100000),(21247/25000)⟩
  tangent := ⟨147186,39001,97986⟩
}
theorem cell2205_valid : cell2205.Valid where
  arc := arc053_valid
  norm := norm2205_valid
  time := time2205_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2206 : CellCertificate := {
  arc := arc069
  norm := norm2206
  time := time2206
  geometry := ⟨(9/16),(762113/1000000),(968279/1000000),(845569/1000000)⟩
  tangent := ⟨147343,39083,97916⟩
}
theorem cell2206_valid : cell2206.Valid where
  arc := arc069_valid
  norm := norm2206_valid
  time := time2206_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2207 : CellCertificate := {
  arc := arc082
  norm := norm2207
  time := time2207
  geometry := ⟨(23/40),(762113/1000000),(968279/1000000),(845569/1000000)⟩
  tangent := ⟨147343,39083,97916⟩
}
theorem cell2207_valid : cell2207.Valid where
  arc := arc082_valid
  norm := norm2207_valid
  time := time2207_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2208 : CellCertificate := {
  arc := arc087
  norm := norm2208
  time := time2208
  geometry := ⟨(47/80),(762113/1000000),(968279/1000000),(845569/1000000)⟩
  tangent := ⟨147343,39083,97916⟩
}
theorem cell2208_valid : cell2208.Valid where
  arc := arc087_valid
  norm := norm2208_valid
  time := time2208_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2209 : CellCertificate := {
  arc := arc091
  norm := norm2209
  time := time2209
  geometry := ⟨(3/5),(762113/1000000),(968279/1000000),(845569/1000000)⟩
  tangent := ⟨147343,39083,97916⟩
}
theorem cell2209_valid : cell2209.Valid where
  arc := arc091_valid
  norm := norm2209_valid
  time := time2209_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch046
import all Strichartz.RadialEndpoint30NormBatch046
public import Strichartz.RadialAssembly30TimeBatch046
import all Strichartz.RadialAssembly30TimeBatch046

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0460 : CellCertificate := {
  arc := arc065
  norm := norm0460
  time := time0460
  geometry := ⟨(11/20),(366561/500000),(192051/200000),(853441/1000000)⟩
  tangent := ⟨106557,19621,120984⟩
}
theorem cell0460_valid : cell0460.Valid where
  arc := arc065_valid
  norm := norm0460_valid
  time := time0460_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0461 : CellCertificate := {
  arc := arc069
  norm := norm0461
  time := time0461
  geometry := ⟨(27539/50000),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0461_valid : cell0461.Valid where
  arc := arc069_valid
  norm := norm0461_valid
  time := time0461_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0462 : CellCertificate := {
  arc := arc071
  norm := norm0462
  time := time0462
  geometry := ⟨(13789/25000),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0462_valid : cell0462.Valid where
  arc := arc071_valid
  norm := norm0462_valid
  time := time0462_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0463 : CellCertificate := {
  arc := arc073
  norm := norm0463
  time := time0463
  geometry := ⟨(27617/50000),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0463_valid : cell0463.Valid where
  arc := arc073_valid
  norm := norm0463_valid
  time := time0463_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0464 : CellCertificate := {
  arc := arc074
  norm := norm0464
  time := time0464
  geometry := ⟨(3457/6250),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0464_valid : cell0464.Valid where
  arc := arc074_valid
  norm := norm0464_valid
  time := time0464_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0465 : CellCertificate := {
  arc := arc075
  norm := norm0465
  time := time0465
  geometry := ⟨(13867/25000),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0465_valid : cell0465.Valid where
  arc := arc075_valid
  norm := norm0465_valid
  time := time0465_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0466 : CellCertificate := {
  arc := arc077
  norm := norm0466
  time := time0466
  geometry := ⟨(89/160),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0466_valid : cell0466.Valid where
  arc := arc077_valid
  norm := norm0466_valid
  time := time0466_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0467 : CellCertificate := {
  arc := arc078
  norm := norm0467
  time := time0467
  geometry := ⟨(55781/100000),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0467_valid : cell0467.Valid where
  arc := arc078_valid
  norm := norm0467_valid
  time := time0467_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0468 : CellCertificate := {
  arc := arc079
  norm := norm0468
  time := time0468
  geometry := ⟨(55937/100000),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0468_valid : cell0468.Valid where
  arc := arc079_valid
  norm := norm0468_valid
  time := time0468_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0469 : CellCertificate := {
  arc := arc080
  norm := norm0469
  time := time0469
  geometry := ⟨(9/16),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0469_valid : cell0469.Valid where
  arc := arc080_valid
  norm := norm0469_valid
  time := time0469_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

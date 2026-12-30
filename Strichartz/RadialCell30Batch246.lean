module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch246
import all Strichartz.RadialEndpoint30NormBatch246
public import Strichartz.RadialAssembly30TimeBatch246
import all Strichartz.RadialAssembly30TimeBatch246

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2460 : CellCertificate := {
  arc := arc009
  norm := norm2460
  time := time2460
  geometry := ⟨(169/400),(6449/10000),(247223/250000),(414699/500000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell2460_valid : cell2460.Valid where
  arc := arc009_valid
  norm := norm2460_valid
  time := time2460_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2461 : CellCertificate := {
  arc := arc010
  norm := norm2461
  time := time2461
  geometry := ⟨(87/200),(6449/10000),(247223/250000),(414699/500000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell2461_valid : cell2461.Valid where
  arc := arc010_valid
  norm := norm2461_valid
  time := time2461_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2462 : CellCertificate := {
  arc := arc012
  norm := norm2462
  time := time2462
  geometry := ⟨(179/400),(6449/10000),(247223/250000),(414699/500000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell2462_valid : cell2462.Valid where
  arc := arc012_valid
  norm := norm2462_valid
  time := time2462_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2463 : CellCertificate := {
  arc := arc014
  norm := norm2463
  time := time2463
  geometry := ⟨(363/800),(6449/10000),(247223/250000),(414699/500000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell2463_valid : cell2463.Valid where
  arc := arc014_valid
  norm := norm2463_valid
  time := time2463_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2464 : CellCertificate := {
  arc := arc015
  norm := norm2464
  time := time2464
  geometry := ⟨(23/50),(6449/10000),(247223/250000),(414699/500000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell2464_valid : cell2464.Valid where
  arc := arc015_valid
  norm := norm2464_valid
  time := time2464_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2465 : CellCertificate := {
  arc := arc017
  norm := norm2465
  time := time2465
  geometry := ⟨(47/100),(43093/62500),(39497/40000),(821519/1000000)⟩
  tangent := ⟨141974,36305,100374⟩
}
theorem cell2465_valid : cell2465.Valid where
  arc := arc017_valid
  norm := norm2465_valid
  time := time2465_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2466 : CellCertificate := {
  arc := arc019
  norm := norm2466
  time := time2466
  geometry := ⟨(12/25),(43093/62500),(39497/40000),(821519/1000000)⟩
  tangent := ⟨141974,36305,100374⟩
}
theorem cell2466_valid : cell2466.Valid where
  arc := arc019_valid
  norm := norm2466_valid
  time := time2466_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2467 : CellCertificate := {
  arc := arc021
  norm := norm2467
  time := time2467
  geometry := ⟨(49/100),(43093/62500),(39497/40000),(821519/1000000)⟩
  tangent := ⟨141974,36305,100374⟩
}
theorem cell2467_valid : cell2467.Valid where
  arc := arc021_valid
  norm := norm2467_valid
  time := time2467_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2468 : CellCertificate := {
  arc := arc023
  norm := norm2468
  time := time2468
  geometry := ⟨(1/2),(43093/62500),(39497/40000),(821519/1000000)⟩
  tangent := ⟨141974,36305,100374⟩
}
theorem cell2468_valid : cell2468.Valid where
  arc := arc023_valid
  norm := norm2468_valid
  time := time2468_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2469 : CellCertificate := {
  arc := arc027
  norm := norm2469
  time := time2469
  geometry := ⟨(41/80),(45197/62500),(984539/1000000),(815941/1000000)⟩
  tangent := ⟨142652,36654,100055⟩
}
theorem cell2469_valid : cell2469.Valid where
  arc := arc027_valid
  norm := norm2469_valid
  time := time2469_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

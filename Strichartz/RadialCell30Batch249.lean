module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch249
import all Strichartz.RadialEndpoint30NormBatch249
public import Strichartz.RadialAssembly30TimeBatch249
import all Strichartz.RadialAssembly30TimeBatch249

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2490 : CellCertificate := {
  arc := arc019
  norm := norm2490
  time := time2490
  geometry := ⟨(12/25),(688879/1000000),(123523/125000),(204831/250000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell2490_valid : cell2490.Valid where
  arc := arc019_valid
  norm := norm2490_valid
  time := time2490_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2491 : CellCertificate := {
  arc := arc021
  norm := norm2491
  time := time2491
  geometry := ⟨(49/100),(688879/1000000),(123523/125000),(204831/250000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell2491_valid : cell2491.Valid where
  arc := arc021_valid
  norm := norm2491_valid
  time := time2491_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2492 : CellCertificate := {
  arc := arc023
  norm := norm2492
  time := time2492
  geometry := ⟨(1/2),(688879/1000000),(123523/125000),(204831/250000)⟩
  tangent := ⟨141788,36209,100463⟩
}
theorem cell2492_valid : cell2492.Valid where
  arc := arc023_valid
  norm := norm2492_valid
  time := time2492_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2493 : CellCertificate := {
  arc := arc027
  norm := norm2493
  time := time2493
  geometry := ⟨(41/80),(723563/1000000),(492659/500000),(406847/500000)⟩
  tangent := ⟨141841,36236,100438⟩
}
theorem cell2493_valid : cell2493.Valid where
  arc := arc027_valid
  norm := norm2493_valid
  time := time2493_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2494 : CellCertificate := {
  arc := arc035
  norm := norm2494
  time := time2494
  geometry := ⟨(21/40),(723563/1000000),(492659/500000),(406847/500000)⟩
  tangent := ⟨141841,36236,100438⟩
}
theorem cell2494_valid : cell2494.Valid where
  arc := arc035_valid
  norm := norm2494_valid
  time := time2494_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2495 : CellCertificate := {
  arc := arc039
  norm := norm2495
  time := time2495
  geometry := ⟨(11/20),(723563/1000000),(492659/500000),(406847/500000)⟩
  tangent := ⟨141841,36236,100438⟩
}
theorem cell2495_valid : cell2495.Valid where
  arc := arc039_valid
  norm := norm2495_valid
  time := time2495_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2496 : CellCertificate := {
  arc := arc069
  norm := norm2496
  time := time2496
  geometry := ⟨(3/5),(152907/200000),(981447/1000000),(404579/500000)⟩
  tangent := ⟨142208,36425,100264⟩
}
theorem cell2496_valid : cell2496.Valid where
  arc := arc069_valid
  norm := norm2496_valid
  time := time2496_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2497 : CellCertificate := {
  arc := arc095
  norm := norm2497
  time := time2497
  geometry := ⟨(17/25),(822311/1000000),(6099/6250),(806017/1000000)⟩
  tangent := ⟨142666,36661,100049⟩
}
theorem cell2497_valid : cell2497.Valid where
  arc := arc095_valid
  norm := norm2497_valid
  time := time2497_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2498 : CellCertificate := {
  arc := arc105
  norm := norm2498
  time := time2498
  geometry := ⟨(4/5),(691049/1000000),(483283/500000),(402631/500000)⟩
  tangent := ⟨142991,36829,99896⟩
}
theorem cell2498_valid : cell2498.Valid where
  arc := arc105_valid
  norm := norm2498_valid
  time := time2498_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2499 : CellCertificate := {
  arc := arc107
  norm := norm2499
  time := time2499
  geometry := ⟨1,(69/100),(953437/1000000),(813591/1000000)⟩
  tangent := ⟨143802,37246,99521⟩
}
theorem cell2499_valid : cell2499.Valid where
  arc := arc107_valid
  norm := norm2499_valid
  time := time2499_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

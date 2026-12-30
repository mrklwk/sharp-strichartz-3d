module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch082
import all Strichartz.RadialEndpoint30NormBatch082
public import Strichartz.RadialAssembly30TimeBatch082
import all Strichartz.RadialAssembly30TimeBatch082

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0820 : CellCertificate := {
  arc := arc087
  norm := norm0820
  time := time0820
  geometry := ⟨(93/160),(386243/500000),(957957/1000000),(170721/200000)⟩
  tangent := ⟨122170,26560,110803⟩
}
theorem cell0820_valid : cell0820.Valid where
  arc := arc087_valid
  norm := norm0820_valid
  time := time0820_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0821 : CellCertificate := {
  arc := arc089
  norm := norm0821
  time := time0821
  geometry := ⟨(47/80),(386243/500000),(957957/1000000),(170721/200000)⟩
  tangent := ⟨122170,26560,110803⟩
}
theorem cell0821_valid : cell0821.Valid where
  arc := arc089_valid
  norm := norm0821_valid
  time := time0821_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0822 : CellCertificate := {
  arc := arc091
  norm := norm0822
  time := time0822
  geometry := ⟨(19/32),(386243/500000),(957957/1000000),(170721/200000)⟩
  tangent := ⟨122170,26560,110803⟩
}
theorem cell0822_valid : cell0822.Valid where
  arc := arc091_valid
  norm := norm0822_valid
  time := time0822_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0823 : CellCertificate := {
  arc := arc093
  norm := norm0823
  time := time0823
  geometry := ⟨(3/5),(386243/500000),(957957/1000000),(170721/200000)⟩
  tangent := ⟨122170,26560,110803⟩
}
theorem cell0823_valid : cell0823.Valid where
  arc := arc093_valid
  norm := norm0823_valid
  time := time0823_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0824 : CellCertificate := {
  arc := arc095
  norm := norm0824
  time := time0824
  geometry := ⟨(121/200),(200931/250000),(953273/1000000),(169831/200000)⟩
  tangent := ⟨122307,26624,110722⟩
}
theorem cell0824_valid : cell0824.Valid where
  arc := arc095_valid
  norm := norm0824_valid
  time := time0824_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0825 : CellCertificate := {
  arc := arc097
  norm := norm0825
  time := time0825
  geometry := ⟨(61/100),(200931/250000),(953273/1000000),(169831/200000)⟩
  tangent := ⟨122307,26624,110722⟩
}
theorem cell0825_valid : cell0825.Valid where
  arc := arc097_valid
  norm := norm0825_valid
  time := time0825_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0826 : CellCertificate := {
  arc := arc098
  norm := norm0826
  time := time0826
  geometry := ⟨(31/50),(200931/250000),(953273/1000000),(169831/200000)⟩
  tangent := ⟨122307,26624,110722⟩
}
theorem cell0826_valid : cell0826.Valid where
  arc := arc098_valid
  norm := norm0826_valid
  time := time0826_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0827 : CellCertificate := {
  arc := arc100
  norm := norm0827
  time := time0827
  geometry := ⟨(63/100),(200931/250000),(953273/1000000),(169831/200000)⟩
  tangent := ⟨122307,26624,110722⟩
}
theorem cell0827_valid : cell0827.Valid where
  arc := arc100_valid
  norm := norm0827_valid
  time := time0827_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0828 : CellCertificate := {
  arc := arc101
  norm := norm0828
  time := time0828
  geometry := ⟨(16/25),(200931/250000),(953273/1000000),(169831/200000)⟩
  tangent := ⟨122307,26624,110722⟩
}
theorem cell0828_valid : cell0828.Valid where
  arc := arc101_valid
  norm := norm0828_valid
  time := time0828_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0829 : CellCertificate := {
  arc := arc102
  norm := norm0829
  time := time0829
  geometry := ⟨(33/50),(200931/250000),(953273/1000000),(169831/200000)⟩
  tangent := ⟨122307,26624,110722⟩
}
theorem cell0829_valid : cell0829.Valid where
  arc := arc102_valid
  norm := norm0829_valid
  time := time0829_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

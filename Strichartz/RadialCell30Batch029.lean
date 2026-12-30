module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch029
import all Strichartz.RadialEndpoint30NormBatch029
public import Strichartz.RadialAssembly30TimeBatch029
import all Strichartz.RadialAssembly30TimeBatch029

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0290 : CellCertificate := {
  arc := arc091
  norm := norm0290
  time := time0290
  geometry := ⟨(3/5),(30507/40000),(957943/1000000),(844483/1000000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0290_valid : cell0290.Valid where
  arc := arc091_valid
  norm := norm0290_valid
  time := time0290_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0291 : CellCertificate := {
  arc := arc095
  norm := norm0291
  time := time0291
  geometry := ⟨(31/50),(795061/1000000),(95339/100000),(8397/10000)⟩
  tangent := ⟨103262,18262,123415⟩
}
theorem cell0291_valid : cell0291.Valid where
  arc := arc095_valid
  norm := norm0291_valid
  time := time0291_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0292 : CellCertificate := {
  arc := arc100
  norm := norm0292
  time := time0292
  geometry := ⟨(16/25),(795061/1000000),(95339/100000),(8397/10000)⟩
  tangent := ⟨103262,18262,123415⟩
}
theorem cell0292_valid : cell0292.Valid where
  arc := arc100_valid
  norm := norm0292_valid
  time := time0292_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0293 : CellCertificate := {
  arc := arc102
  norm := norm0293
  time := time0293
  geometry := ⟨(17/25),(795061/1000000),(95339/100000),(8397/10000)⟩
  tangent := ⟨103262,18262,123415⟩
}
theorem cell0293_valid : cell0293.Valid where
  arc := arc102_valid
  norm := norm0293_valid
  time := time0293_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0294 : CellCertificate := {
  arc := arc105
  norm := norm0294
  time := time0294
  geometry := ⟨(4/5),(26331/31250),(944573/1000000),(837329/1000000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0294_valid : cell0294.Valid where
  arc := arc105_valid
  norm := norm0294_valid
  time := time0294_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0295 : CellCertificate := {
  arc := arc107
  norm := norm0295
  time := time0295
  geometry := ⟨1,(69/100),(58159/62500),(210399/250000)⟩
  tangent := ⟨101679,17623,124625⟩
}
theorem cell0295_valid : cell0295.Valid where
  arc := arc107_valid
  norm := norm0295_valid
  time := time0295_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0296 : CellCertificate := {
  arc := arc000
  norm := norm0296
  time := time0296
  geometry := ⟨(41/100),(296409/500000),(455163/500000),(867453/1000000)⟩
  tangent := ⟨104875,18922,122212⟩
}
theorem cell0296_valid : cell0296.Valid where
  arc := arc000_valid
  norm := norm0296_valid
  time := time0296_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0297 : CellCertificate := {
  arc := arc009
  norm := norm0297
  time := time0297
  geometry := ⟨(87/200),(557159/1000000),(47447/50000),(877977/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0297_valid : cell0297.Valid where
  arc := arc009_valid
  norm := norm0297_valid
  time := time0297_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0298 : CellCertificate := {
  arc := arc012
  norm := norm0298
  time := time0298
  geometry := ⟨(23/50),(557159/1000000),(47447/50000),(877977/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0298_valid : cell0298.Valid where
  arc := arc012_valid
  norm := norm0298_valid
  time := time0298_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0299 : CellCertificate := {
  arc := arc017
  norm := norm0299
  time := time0299
  geometry := ⟨(47/100),(330829/500000),(959653/1000000),(215411/250000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0299_valid : cell0299.Valid where
  arc := arc017_valid
  norm := norm0299_valid
  time := time0299_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

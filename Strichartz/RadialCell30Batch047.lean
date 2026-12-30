module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch047
import all Strichartz.RadialEndpoint30NormBatch047
public import Strichartz.RadialAssembly30TimeBatch047
import all Strichartz.RadialAssembly30TimeBatch047

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0470 : CellCertificate := {
  arc := arc082
  norm := norm0470
  time := time0470
  geometry := ⟨(28281/50000),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0470_valid : cell0470.Valid where
  arc := arc082_valid
  norm := norm0470_valid
  time := time0470_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0471 : CellCertificate := {
  arc := arc084
  norm := norm0471
  time := time0471
  geometry := ⟨(91/160),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0471_valid : cell0471.Valid where
  arc := arc084_valid
  norm := norm0471_valid
  time := time0471_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0472 : CellCertificate := {
  arc := arc085
  norm := norm0472
  time := time0472
  geometry := ⟨(57187/100000),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0472_valid : cell0472.Valid where
  arc := arc085_valid
  norm := norm0472_valid
  time := time0472_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0473 : CellCertificate := {
  arc := arc086
  norm := norm0473
  time := time0473
  geometry := ⟨(23/40),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0473_valid : cell0473.Valid where
  arc := arc086_valid
  norm := norm0473_valid
  time := time0473_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0474 : CellCertificate := {
  arc := arc087
  norm := norm0474
  time := time0474
  geometry := ⟨(14453/25000),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0474_valid : cell0474.Valid where
  arc := arc087_valid
  norm := norm0474_valid
  time := time0474_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0475 : CellCertificate := {
  arc := arc088
  norm := norm0475
  time := time0475
  geometry := ⟨(93/160),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0475_valid : cell0475.Valid where
  arc := arc088_valid
  norm := norm0475_valid
  time := time0475_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0476 : CellCertificate := {
  arc := arc089
  norm := norm0476
  time := time0476
  geometry := ⟨(58437/100000),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0476_valid : cell0476.Valid where
  arc := arc089_valid
  norm := norm0476_valid
  time := time0476_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0477 : CellCertificate := {
  arc := arc090
  norm := norm0477
  time := time0477
  geometry := ⟨(47/80),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0477_valid : cell0477.Valid where
  arc := arc090_valid
  norm := norm0477_valid
  time := time0477_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0478 : CellCertificate := {
  arc := arc091
  norm := norm0478
  time := time0478
  geometry := ⟨(29531/50000),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0478_valid : cell0478.Valid where
  arc := arc091_valid
  norm := norm0478_valid
  time := time0478_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0479 : CellCertificate := {
  arc := arc092
  norm := norm0479
  time := time0479
  geometry := ⟨(19/32),(383141/500000),(478887/500000),(847361/1000000)⟩
  tangent := ⟨106510,19601,121019⟩
}
theorem cell0479_valid : cell0479.Valid where
  arc := arc092_valid
  norm := norm0479_valid
  time := time0479_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

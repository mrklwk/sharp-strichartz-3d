module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch065
import all Strichartz.RadialEndpoint30NormBatch065
public import Strichartz.RadialAssembly30TimeBatch065
import all Strichartz.RadialAssembly30TimeBatch065

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0650 : CellCertificate := {
  arc := arc078
  norm := norm0650
  time := time0650
  geometry := ⟨(55937/100000),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0650_valid : cell0650.Valid where
  arc := arc078_valid
  norm := norm0650_valid
  time := time0650_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0651 : CellCertificate := {
  arc := arc080
  norm := norm0651
  time := time0651
  geometry := ⟨(9/16),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0651_valid : cell0651.Valid where
  arc := arc080_valid
  norm := norm0651_valid
  time := time0651_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0652 : CellCertificate := {
  arc := arc082
  norm := norm0652
  time := time0652
  geometry := ⟨(28281/50000),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0652_valid : cell0652.Valid where
  arc := arc082_valid
  norm := norm0652_valid
  time := time0652_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0653 : CellCertificate := {
  arc := arc084
  norm := norm0653
  time := time0653
  geometry := ⟨(91/160),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0653_valid : cell0653.Valid where
  arc := arc084_valid
  norm := norm0653_valid
  time := time0653_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0654 : CellCertificate := {
  arc := arc085
  norm := norm0654
  time := time0654
  geometry := ⟨(57187/100000),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0654_valid : cell0654.Valid where
  arc := arc085_valid
  norm := norm0654_valid
  time := time0654_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0655 : CellCertificate := {
  arc := arc086
  norm := norm0655
  time := time0655
  geometry := ⟨(23/40),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0655_valid : cell0655.Valid where
  arc := arc086_valid
  norm := norm0655_valid
  time := time0655_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0656 : CellCertificate := {
  arc := arc087
  norm := norm0656
  time := time0656
  geometry := ⟨(14453/25000),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0656_valid : cell0656.Valid where
  arc := arc087_valid
  norm := norm0656_valid
  time := time0656_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0657 : CellCertificate := {
  arc := arc088
  norm := norm0657
  time := time0657
  geometry := ⟨(93/160),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0657_valid : cell0657.Valid where
  arc := arc088_valid
  norm := norm0657_valid
  time := time0657_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0658 : CellCertificate := {
  arc := arc089
  norm := norm0658
  time := time0658
  geometry := ⟨(58437/100000),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0658_valid : cell0658.Valid where
  arc := arc089_valid
  norm := norm0658_valid
  time := time0658_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0659 : CellCertificate := {
  arc := arc090
  norm := norm0659
  time := time0659
  geometry := ⟨(47/80),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0659_valid : cell0659.Valid where
  arc := arc090_valid
  norm := norm0659_valid
  time := time0659_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

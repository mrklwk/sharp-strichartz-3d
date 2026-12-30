module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch064
import all Strichartz.RadialEndpoint30NormBatch064
public import Strichartz.RadialAssembly30TimeBatch064
import all Strichartz.RadialAssembly30TimeBatch064

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0640 : CellCertificate := {
  arc := arc048
  norm := norm0640
  time := time0640
  geometry := ⟨(27031/50000),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0640_valid : cell0640.Valid where
  arc := arc048_valid
  norm := norm0640_valid
  time := time0640_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0641 : CellCertificate := {
  arc := arc049
  norm := norm0641
  time := time0641
  geometry := ⟨(27109/50000),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0641_valid : cell0641.Valid where
  arc := arc049_valid
  norm := norm0641_valid
  time := time0641_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0642 : CellCertificate := {
  arc := arc051
  norm := norm0642
  time := time0642
  geometry := ⟨(87/160),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0642_valid : cell0642.Valid where
  arc := arc051_valid
  norm := norm0642_valid
  time := time0642_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0643 : CellCertificate := {
  arc := arc053
  norm := norm0643
  time := time0643
  geometry := ⟨(54531/100000),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0643_valid : cell0643.Valid where
  arc := arc053_valid
  norm := norm0643_valid
  time := time0643_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0644 : CellCertificate := {
  arc := arc055
  norm := norm0644
  time := time0644
  geometry := ⟨(54687/100000),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0644_valid : cell0644.Valid where
  arc := arc055_valid
  norm := norm0644_valid
  time := time0644_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0645 : CellCertificate := {
  arc := arc059
  norm := norm0645
  time := time0645
  geometry := ⟨(54843/100000),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0645_valid : cell0645.Valid where
  arc := arc059_valid
  norm := norm0645_valid
  time := time0645_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0646 : CellCertificate := {
  arc := arc063
  norm := norm0646
  time := time0646
  geometry := ⟨(11/20),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0646_valid : cell0646.Valid where
  arc := arc063_valid
  norm := norm0646_valid
  time := time0646_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0647 : CellCertificate := {
  arc := arc069
  norm := norm0647
  time := time0647
  geometry := ⟨(13789/25000),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0647_valid : cell0647.Valid where
  arc := arc069_valid
  norm := norm0647_valid
  time := time0647_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0648 : CellCertificate := {
  arc := arc073
  norm := norm0648
  time := time0648
  geometry := ⟨(3457/6250),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0648_valid : cell0648.Valid where
  arc := arc073_valid
  norm := norm0648_valid
  time := time0648_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0649 : CellCertificate := {
  arc := arc075
  norm := norm0649
  time := time0649
  geometry := ⟨(89/160),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0649_valid : cell0649.Valid where
  arc := arc075_valid
  norm := norm0649_valid
  time := time0649_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

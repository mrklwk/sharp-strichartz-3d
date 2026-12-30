module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch070
import all Strichartz.RadialEndpoint30NormBatch070
public import Strichartz.RadialAssembly30TimeBatch070
import all Strichartz.RadialAssembly30TimeBatch070

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0700 : CellCertificate := {
  arc := arc053
  norm := norm0700
  time := time0700
  geometry := ⟨(54531/100000),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0700_valid : cell0700.Valid where
  arc := arc053_valid
  norm := norm0700_valid
  time := time0700_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0701 : CellCertificate := {
  arc := arc055
  norm := norm0701
  time := time0701
  geometry := ⟨(54687/100000),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0701_valid : cell0701.Valid where
  arc := arc055_valid
  norm := norm0701_valid
  time := time0701_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0702 : CellCertificate := {
  arc := arc059
  norm := norm0702
  time := time0702
  geometry := ⟨(54843/100000),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0702_valid : cell0702.Valid where
  arc := arc059_valid
  norm := norm0702_valid
  time := time0702_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0703 : CellCertificate := {
  arc := arc063
  norm := norm0703
  time := time0703
  geometry := ⟨(11/20),(73777/100000),(960437/1000000),(857191/1000000)⟩
  tangent := ⟨116744,24062,114112⟩
}
theorem cell0703_valid : cell0703.Valid where
  arc := arc063_valid
  norm := norm0703_valid
  time := time0703_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0704 : CellCertificate := {
  arc := arc069
  norm := norm0704
  time := time0704
  geometry := ⟨(13789/25000),(192567/250000),(478951/500000),(851433/1000000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell0704_valid : cell0704.Valid where
  arc := arc069_valid
  norm := norm0704_valid
  time := time0704_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0705 : CellCertificate := {
  arc := arc073
  norm := norm0705
  time := time0705
  geometry := ⟨(3457/6250),(192567/250000),(478951/500000),(851433/1000000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell0705_valid : cell0705.Valid where
  arc := arc073_valid
  norm := norm0705_valid
  time := time0705_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0706 : CellCertificate := {
  arc := arc075
  norm := norm0706
  time := time0706
  geometry := ⟨(89/160),(192567/250000),(478951/500000),(851433/1000000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell0706_valid : cell0706.Valid where
  arc := arc075_valid
  norm := norm0706_valid
  time := time0706_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0707 : CellCertificate := {
  arc := arc078
  norm := norm0707
  time := time0707
  geometry := ⟨(55937/100000),(192567/250000),(478951/500000),(851433/1000000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell0707_valid : cell0707.Valid where
  arc := arc078_valid
  norm := norm0707_valid
  time := time0707_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0708 : CellCertificate := {
  arc := arc080
  norm := norm0708
  time := time0708
  geometry := ⟨(9/16),(192567/250000),(478951/500000),(851433/1000000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell0708_valid : cell0708.Valid where
  arc := arc080_valid
  norm := norm0708_valid
  time := time0708_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0709 : CellCertificate := {
  arc := arc082
  norm := norm0709
  time := time0709
  geometry := ⟨(28281/50000),(192567/250000),(478951/500000),(851433/1000000)⟩
  tangent := ⟨116747,24063,114111⟩
}
theorem cell0709_valid : cell0709.Valid where
  arc := arc082_valid
  norm := norm0709_valid
  time := time0709_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch091
import all Strichartz.RadialEndpoint30NormBatch091
public import Strichartz.RadialAssembly30TimeBatch091
import all Strichartz.RadialAssembly30TimeBatch091

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0910 : CellCertificate := {
  arc := arc047
  norm := norm0910
  time := time0910
  geometry := ⟨(27031/50000),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0910_valid : cell0910.Valid where
  arc := arc047_valid
  norm := norm0910_valid
  time := time0910_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0911 : CellCertificate := {
  arc := arc049
  norm := norm0911
  time := time0911
  geometry := ⟨(27109/50000),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0911_valid : cell0911.Valid where
  arc := arc049_valid
  norm := norm0911_valid
  time := time0911_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0912 : CellCertificate := {
  arc := arc051
  norm := norm0912
  time := time0912
  geometry := ⟨(87/160),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0912_valid : cell0912.Valid where
  arc := arc051_valid
  norm := norm0912_valid
  time := time0912_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0913 : CellCertificate := {
  arc := arc053
  norm := norm0913
  time := time0913
  geometry := ⟨(54531/100000),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0913_valid : cell0913.Valid where
  arc := arc053_valid
  norm := norm0913_valid
  time := time0913_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0914 : CellCertificate := {
  arc := arc055
  norm := norm0914
  time := time0914
  geometry := ⟨(54687/100000),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0914_valid : cell0914.Valid where
  arc := arc055_valid
  norm := norm0914_valid
  time := time0914_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0915 : CellCertificate := {
  arc := arc059
  norm := norm0915
  time := time0915
  geometry := ⟨(54843/100000),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0915_valid : cell0915.Valid where
  arc := arc059_valid
  norm := norm0915_valid
  time := time0915_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0916 : CellCertificate := {
  arc := arc063
  norm := norm0916
  time := time0916
  geometry := ⟨(11/20),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0916_valid : cell0916.Valid where
  arc := arc063_valid
  norm := norm0916_valid
  time := time0916_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0917 : CellCertificate := {
  arc := arc069
  norm := norm0917
  time := time0917
  geometry := ⟨(13789/25000),(193611/250000),(958001/1000000),(427909/500000)⟩
  tangent := ⟨129709,30163,106554⟩
}
theorem cell0917_valid : cell0917.Valid where
  arc := arc069_valid
  norm := norm0917_valid
  time := time0917_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0918 : CellCertificate := {
  arc := arc073
  norm := norm0918
  time := time0918
  geometry := ⟨(3457/6250),(193611/250000),(958001/1000000),(427909/500000)⟩
  tangent := ⟨129709,30163,106554⟩
}
theorem cell0918_valid : cell0918.Valid where
  arc := arc073_valid
  norm := norm0918_valid
  time := time0918_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0919 : CellCertificate := {
  arc := arc075
  norm := norm0919
  time := time0919
  geometry := ⟨(89/160),(193611/250000),(958001/1000000),(427909/500000)⟩
  tangent := ⟨129709,30163,106554⟩
}
theorem cell0919_valid : cell0919.Valid where
  arc := arc075_valid
  norm := norm0919_valid
  time := time0919_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

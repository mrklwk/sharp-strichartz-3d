module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch092
import all Strichartz.RadialEndpoint30NormBatch092
public import Strichartz.RadialAssembly30TimeBatch092
import all Strichartz.RadialAssembly30TimeBatch092

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0920 : CellCertificate := {
  arc := arc078
  norm := norm0920
  time := time0920
  geometry := ⟨(55937/100000),(193611/250000),(958001/1000000),(427909/500000)⟩
  tangent := ⟨129709,30163,106554⟩
}
theorem cell0920_valid : cell0920.Valid where
  arc := arc078_valid
  norm := norm0920_valid
  time := time0920_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0921 : CellCertificate := {
  arc := arc080
  norm := norm0921
  time := time0921
  geometry := ⟨(9/16),(193611/250000),(958001/1000000),(427909/500000)⟩
  tangent := ⟨129709,30163,106554⟩
}
theorem cell0921_valid : cell0921.Valid where
  arc := arc080_valid
  norm := norm0921_valid
  time := time0921_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0922 : CellCertificate := {
  arc := arc082
  norm := norm0922
  time := time0922
  geometry := ⟨(28281/50000),(193611/250000),(958001/1000000),(427909/500000)⟩
  tangent := ⟨129709,30163,106554⟩
}
theorem cell0922_valid : cell0922.Valid where
  arc := arc082_valid
  norm := norm0922_valid
  time := time0922_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0923 : CellCertificate := {
  arc := arc084
  norm := norm0923
  time := time0923
  geometry := ⟨(91/160),(193611/250000),(958001/1000000),(427909/500000)⟩
  tangent := ⟨129709,30163,106554⟩
}
theorem cell0923_valid : cell0923.Valid where
  arc := arc084_valid
  norm := norm0923_valid
  time := time0923_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0924 : CellCertificate := {
  arc := arc085
  norm := norm0924
  time := time0924
  geometry := ⟨(23/40),(193611/250000),(958001/1000000),(427909/500000)⟩
  tangent := ⟨129709,30163,106554⟩
}
theorem cell0924_valid : cell0924.Valid where
  arc := arc085_valid
  norm := norm0924_valid
  time := time0924_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0925 : CellCertificate := {
  arc := arc087
  norm := norm0925
  time := time0925
  geometry := ⟨(93/160),(193611/250000),(958001/1000000),(427909/500000)⟩
  tangent := ⟨129709,30163,106554⟩
}
theorem cell0925_valid : cell0925.Valid where
  arc := arc087_valid
  norm := norm0925_valid
  time := time0925_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0926 : CellCertificate := {
  arc := arc089
  norm := norm0926
  time := time0926
  geometry := ⟨(47/80),(193611/250000),(958001/1000000),(427909/500000)⟩
  tangent := ⟨129709,30163,106554⟩
}
theorem cell0926_valid : cell0926.Valid where
  arc := arc089_valid
  norm := norm0926_valid
  time := time0926_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0927 : CellCertificate := {
  arc := arc091
  norm := norm0927
  time := time0927
  geometry := ⟨(19/32),(193611/250000),(958001/1000000),(427909/500000)⟩
  tangent := ⟨129709,30163,106554⟩
}
theorem cell0927_valid : cell0927.Valid where
  arc := arc091_valid
  norm := norm0927_valid
  time := time0927_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0928 : CellCertificate := {
  arc := arc093
  norm := norm0928
  time := time0928
  geometry := ⟨(3/5),(193611/250000),(958001/1000000),(427909/500000)⟩
  tangent := ⟨129709,30163,106554⟩
}
theorem cell0928_valid : cell0928.Valid where
  arc := arc093_valid
  norm := norm0928_valid
  time := time0928_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0929 : CellCertificate := {
  arc := arc095
  norm := norm0929
  time := time0929
  geometry := ⟨(61/100),(805309/1000000),(953313/1000000),(851423/1000000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell0929_valid : cell0929.Valid where
  arc := arc095_valid
  norm := norm0929_valid
  time := time0929_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

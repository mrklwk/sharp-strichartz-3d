module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch086
import all Strichartz.RadialEndpoint30NormBatch086
public import Strichartz.RadialAssembly30TimeBatch086
import all Strichartz.RadialAssembly30TimeBatch086

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0860 : CellCertificate := {
  arc := arc051
  norm := norm0860
  time := time0860
  geometry := ⟨(87/160),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0860_valid : cell0860.Valid where
  arc := arc051_valid
  norm := norm0860_valid
  time := time0860_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0861 : CellCertificate := {
  arc := arc053
  norm := norm0861
  time := time0861
  geometry := ⟨(54531/100000),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0861_valid : cell0861.Valid where
  arc := arc053_valid
  norm := norm0861_valid
  time := time0861_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0862 : CellCertificate := {
  arc := arc055
  norm := norm0862
  time := time0862
  geometry := ⟨(54687/100000),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0862_valid : cell0862.Valid where
  arc := arc055_valid
  norm := norm0862_valid
  time := time0862_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0863 : CellCertificate := {
  arc := arc059
  norm := norm0863
  time := time0863
  geometry := ⟨(54843/100000),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0863_valid : cell0863.Valid where
  arc := arc059_valid
  norm := norm0863_valid
  time := time0863_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0864 : CellCertificate := {
  arc := arc063
  norm := norm0864
  time := time0864
  geometry := ⟨(11/20),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0864_valid : cell0864.Valid where
  arc := arc063_valid
  norm := norm0864_valid
  time := time0864_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0865 : CellCertificate := {
  arc := arc069
  norm := norm0865
  time := time0865
  geometry := ⟨(13789/25000),(773359/1000000),(957991/1000000),(854673/1000000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0865_valid : cell0865.Valid where
  arc := arc069_valid
  norm := norm0865_valid
  time := time0865_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0866 : CellCertificate := {
  arc := arc073
  norm := norm0866
  time := time0866
  geometry := ⟨(3457/6250),(773359/1000000),(957991/1000000),(854673/1000000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0866_valid : cell0866.Valid where
  arc := arc073_valid
  norm := norm0866_valid
  time := time0866_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0867 : CellCertificate := {
  arc := arc075
  norm := norm0867
  time := time0867
  geometry := ⟨(89/160),(773359/1000000),(957991/1000000),(854673/1000000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0867_valid : cell0867.Valid where
  arc := arc075_valid
  norm := norm0867_valid
  time := time0867_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0868 : CellCertificate := {
  arc := arc078
  norm := norm0868
  time := time0868
  geometry := ⟨(55937/100000),(773359/1000000),(957991/1000000),(854673/1000000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0868_valid : cell0868.Valid where
  arc := arc078_valid
  norm := norm0868_valid
  time := time0868_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0869 : CellCertificate := {
  arc := arc080
  norm := norm0869
  time := time0869
  geometry := ⟨(9/16),(773359/1000000),(957991/1000000),(854673/1000000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0869_valid : cell0869.Valid where
  arc := arc080_valid
  norm := norm0869_valid
  time := time0869_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

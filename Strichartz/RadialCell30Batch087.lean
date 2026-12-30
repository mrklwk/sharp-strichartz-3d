module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch087
import all Strichartz.RadialEndpoint30NormBatch087
public import Strichartz.RadialAssembly30TimeBatch087
import all Strichartz.RadialAssembly30TimeBatch087

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0870 : CellCertificate := {
  arc := arc082
  norm := norm0870
  time := time0870
  geometry := ⟨(28281/50000),(773359/1000000),(957991/1000000),(854673/1000000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0870_valid : cell0870.Valid where
  arc := arc082_valid
  norm := norm0870_valid
  time := time0870_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0871 : CellCertificate := {
  arc := arc084
  norm := norm0871
  time := time0871
  geometry := ⟨(91/160),(773359/1000000),(957991/1000000),(854673/1000000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0871_valid : cell0871.Valid where
  arc := arc084_valid
  norm := norm0871_valid
  time := time0871_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0872 : CellCertificate := {
  arc := arc085
  norm := norm0872
  time := time0872
  geometry := ⟨(23/40),(773359/1000000),(957991/1000000),(854673/1000000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0872_valid : cell0872.Valid where
  arc := arc085_valid
  norm := norm0872_valid
  time := time0872_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0873 : CellCertificate := {
  arc := arc087
  norm := norm0873
  time := time0873
  geometry := ⟨(93/160),(773359/1000000),(957991/1000000),(854673/1000000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0873_valid : cell0873.Valid where
  arc := arc087_valid
  norm := norm0873_valid
  time := time0873_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0874 : CellCertificate := {
  arc := arc089
  norm := norm0874
  time := time0874
  geometry := ⟨(47/80),(773359/1000000),(957991/1000000),(854673/1000000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0874_valid : cell0874.Valid where
  arc := arc089_valid
  norm := norm0874_valid
  time := time0874_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0875 : CellCertificate := {
  arc := arc091
  norm := norm0875
  time := time0875
  geometry := ⟨(19/32),(773359/1000000),(957991/1000000),(854673/1000000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0875_valid : cell0875.Valid where
  arc := arc091_valid
  norm := norm0875_valid
  time := time0875_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0876 : CellCertificate := {
  arc := arc093
  norm := norm0876
  time := time0876
  geometry := ⟨(3/5),(773359/1000000),(957991/1000000),(854673/1000000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0876_valid : cell0876.Valid where
  arc := arc093_valid
  norm := norm0876_valid
  time := time0876_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0877 : CellCertificate := {
  arc := arc095
  norm := norm0877
  time := time0877
  geometry := ⟨(61/100),(804553/1000000),(953291/1000000),(212579/250000)⟩
  tangent := ⟨125902,28325,108652⟩
}
theorem cell0877_valid : cell0877.Valid where
  arc := arc095_valid
  norm := norm0877_valid
  time := time0877_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0878 : CellCertificate := {
  arc := arc098
  norm := norm0878
  time := time0878
  geometry := ⟨(31/50),(804553/1000000),(953291/1000000),(212579/250000)⟩
  tangent := ⟨125902,28325,108652⟩
}
theorem cell0878_valid : cell0878.Valid where
  arc := arc098_valid
  norm := norm0878_valid
  time := time0878_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0879 : CellCertificate := {
  arc := arc100
  norm := norm0879
  time := time0879
  geometry := ⟨(16/25),(804553/1000000),(953291/1000000),(212579/250000)⟩
  tangent := ⟨125902,28325,108652⟩
}
theorem cell0879_valid : cell0879.Valid where
  arc := arc100_valid
  norm := norm0879_valid
  time := time0879_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

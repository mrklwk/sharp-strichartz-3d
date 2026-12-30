module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch084
import all Strichartz.RadialEndpoint30NormBatch084
public import Strichartz.RadialAssembly30TimeBatch084
import all Strichartz.RadialAssembly30TimeBatch084

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0840 : CellCertificate := {
  arc := arc019
  norm := norm0840
  time := time0840
  geometry := ⟨(12/25),(340961/500000),(480223/500000),(869203/1000000)⟩
  tangent := ⟨125895,28322,108656⟩
}
theorem cell0840_valid : cell0840.Valid where
  arc := arc019_valid
  norm := norm0840_valid
  time := time0840_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0841 : CellCertificate := {
  arc := arc021
  norm := norm0841
  time := time0841
  geometry := ⟨(97/200),(340961/500000),(480223/500000),(869203/1000000)⟩
  tangent := ⟨125895,28322,108656⟩
}
theorem cell0841_valid : cell0841.Valid where
  arc := arc021_valid
  norm := norm0841_valid
  time := time0841_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0842 : CellCertificate := {
  arc := arc022
  norm := norm0842
  time := time0842
  geometry := ⟨(49/100),(340961/500000),(480223/500000),(869203/1000000)⟩
  tangent := ⟨125895,28322,108656⟩
}
theorem cell0842_valid : cell0842.Valid where
  arc := arc022_valid
  norm := norm0842_valid
  time := time0842_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0843 : CellCertificate := {
  arc := arc023
  norm := norm0843
  time := time0843
  geometry := ⟨(99/200),(340961/500000),(480223/500000),(869203/1000000)⟩
  tangent := ⟨125895,28322,108656⟩
}
theorem cell0843_valid : cell0843.Valid where
  arc := arc023_valid
  norm := norm0843_valid
  time := time0843_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0844 : CellCertificate := {
  arc := arc025
  norm := norm0844
  time := time0844
  geometry := ⟨(199/400),(340961/500000),(480223/500000),(869203/1000000)⟩
  tangent := ⟨125895,28322,108656⟩
}
theorem cell0844_valid : cell0844.Valid where
  arc := arc025_valid
  norm := norm0844_valid
  time := time0844_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0845 : CellCertificate := {
  arc := arc026
  norm := norm0845
  time := time0845
  geometry := ⟨(1/2),(340961/500000),(480223/500000),(869203/1000000)⟩
  tangent := ⟨125895,28322,108656⟩
}
theorem cell0845_valid : cell0845.Valid where
  arc := arc026_valid
  norm := norm0845_valid
  time := time0845_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0846 : CellCertificate := {
  arc := arc027
  norm := norm0846
  time := time0846
  geometry := ⟨(6289/12500),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0846_valid : cell0846.Valid where
  arc := arc027_valid
  norm := norm0846_valid
  time := time0846_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0847 : CellCertificate := {
  arc := arc029
  norm := norm0847
  time := time0847
  geometry := ⟨(81/160),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0847_valid : cell0847.Valid where
  arc := arc029_valid
  norm := norm0847_valid
  time := time0847_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0848 : CellCertificate := {
  arc := arc031
  norm := norm0848
  time := time0848
  geometry := ⟨(50937/100000),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0848_valid : cell0848.Valid where
  arc := arc031_valid
  norm := norm0848_valid
  time := time0848_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0849 : CellCertificate := {
  arc := arc033
  norm := norm0849
  time := time0849
  geometry := ⟨(41/80),(371187/500000),(15008/15625),(430209/500000)⟩
  tangent := ⟨125897,28323,108654⟩
}
theorem cell0849_valid : cell0849.Valid where
  arc := arc033_valid
  norm := norm0849_valid
  time := time0849_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

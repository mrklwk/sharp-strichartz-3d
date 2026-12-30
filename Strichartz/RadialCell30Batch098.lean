module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch098
import all Strichartz.RadialEndpoint30NormBatch098
public import Strichartz.RadialAssembly30TimeBatch098
import all Strichartz.RadialAssembly30TimeBatch098

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0980 : CellCertificate := {
  arc := arc087
  norm := norm0980
  time := time0980
  geometry := ⟨(93/160),(775127/1000000),(958063/1000000),(856817/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0980_valid : cell0980.Valid where
  arc := arc087_valid
  norm := norm0980_valid
  time := time0980_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0981 : CellCertificate := {
  arc := arc089
  norm := norm0981
  time := time0981
  geometry := ⟨(47/80),(775127/1000000),(958063/1000000),(856817/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0981_valid : cell0981.Valid where
  arc := arc089_valid
  norm := norm0981_valid
  time := time0981_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0982 : CellCertificate := {
  arc := arc091
  norm := norm0982
  time := time0982
  geometry := ⟨(19/32),(775127/1000000),(958063/1000000),(856817/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0982_valid : cell0982.Valid where
  arc := arc091_valid
  norm := norm0982_valid
  time := time0982_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0983 : CellCertificate := {
  arc := arc093
  norm := norm0983
  time := time0983
  geometry := ⟨(3/5),(775127/1000000),(958063/1000000),(856817/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0983_valid : cell0983.Valid where
  arc := arc093_valid
  norm := norm0983_valid
  time := time0983_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0984 : CellCertificate := {
  arc := arc095
  norm := norm0984
  time := time0984
  geometry := ⟨(61/100),(403077/500000),(953353/1000000),(852513/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0984_valid : cell0984.Valid where
  arc := arc095_valid
  norm := norm0984_valid
  time := time0984_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0985 : CellCertificate := {
  arc := arc098
  norm := norm0985
  time := time0985
  geometry := ⟨(31/50),(403077/500000),(953353/1000000),(852513/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0985_valid : cell0985.Valid where
  arc := arc098_valid
  norm := norm0985_valid
  time := time0985_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0986 : CellCertificate := {
  arc := arc100
  norm := norm0986
  time := time0986
  geometry := ⟨(16/25),(403077/500000),(953353/1000000),(852513/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0986_valid : cell0986.Valid where
  arc := arc100_valid
  norm := norm0986_valid
  time := time0986_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0987 : CellCertificate := {
  arc := arc102
  norm := norm0987
  time := time0987
  geometry := ⟨(33/50),(403077/500000),(953353/1000000),(852513/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0987_valid : cell0987.Valid where
  arc := arc102_valid
  norm := norm0987_valid
  time := time0987_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0988 : CellCertificate := {
  arc := arc104
  norm := norm0988
  time := time0988
  geometry := ⟨(17/25),(403077/500000),(953353/1000000),(852513/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0988_valid : cell0988.Valid where
  arc := arc104_valid
  norm := norm0988_valid
  time := time0988_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0989 : CellCertificate := {
  arc := arc105
  norm := norm0989
  time := time0989
  geometry := ⟨(37/50),(851721/1000000),(944313/1000000),(42543/50000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0989_valid : cell0989.Valid where
  arc := arc105_valid
  norm := norm0989_valid
  time := time0989_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch199
import all Strichartz.RadialEndpoint30NormBatch199
public import Strichartz.RadialAssembly30TimeBatch199
import all Strichartz.RadialAssembly30TimeBatch199

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1990 : CellCertificate := {
  arc := arc059
  norm := norm1990
  time := time1990
  geometry := ⟨(11/20),(751743/1000000),(481539/500000),(869189/1000000)⟩
  tangent := ⟨148908,39902,97224⟩
}
theorem cell1990_valid : cell1990.Valid where
  arc := arc059_valid
  norm := norm1990_valid
  time := time1990_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1991 : CellCertificate := {
  arc := arc069
  norm := norm1991
  time := time1991
  geometry := ⟨(89/160),(775459/1000000),(959777/1000000),(216161/250000)⟩
  tangent := ⟨148965,39931,97201⟩
}
theorem cell1991_valid : cell1991.Valid where
  arc := arc069_valid
  norm := norm1991_valid
  time := time1991_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1992 : CellCertificate := {
  arc := arc078
  norm := norm1992
  time := time1992
  geometry := ⟨(9/16),(775459/1000000),(959777/1000000),(216161/250000)⟩
  tangent := ⟨148965,39931,97201⟩
}
theorem cell1992_valid : cell1992.Valid where
  arc := arc078_valid
  norm := norm1992_valid
  time := time1992_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1993 : CellCertificate := {
  arc := arc082
  norm := norm1993
  time := time1993
  geometry := ⟨(23/40),(775459/1000000),(959777/1000000),(216161/250000)⟩
  tangent := ⟨148965,39931,97201⟩
}
theorem cell1993_valid : cell1993.Valid where
  arc := arc082_valid
  norm := norm1993_valid
  time := time1993_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1994 : CellCertificate := {
  arc := arc087
  norm := norm1994
  time := time1994
  geometry := ⟨(47/80),(775459/1000000),(959777/1000000),(216161/250000)⟩
  tangent := ⟨148965,39931,97201⟩
}
theorem cell1994_valid : cell1994.Valid where
  arc := arc087_valid
  norm := norm1994_valid
  time := time1994_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1995 : CellCertificate := {
  arc := arc091
  norm := norm1995
  time := time1995
  geometry := ⟨(3/5),(775459/1000000),(959777/1000000),(216161/250000)⟩
  tangent := ⟨148965,39931,97201⟩
}
theorem cell1995_valid : cell1995.Valid where
  arc := arc091_valid
  norm := norm1995_valid
  time := time1995_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1996 : CellCertificate := {
  arc := arc095
  norm := norm1996
  time := time1996
  geometry := ⟨(31/50),(161131/200000),(47717/50000),(215301/250000)⟩
  tangent := ⟨149495,40209,96969⟩
}
theorem cell1996_valid : cell1996.Valid where
  arc := arc095_valid
  norm := norm1996_valid
  time := time1996_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1997 : CellCertificate := {
  arc := arc100
  norm := norm1997
  time := time1997
  geometry := ⟨(16/25),(161131/200000),(47717/50000),(215301/250000)⟩
  tangent := ⟨149495,40209,96969⟩
}
theorem cell1997_valid : cell1997.Valid where
  arc := arc100_valid
  norm := norm1997_valid
  time := time1997_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1998 : CellCertificate := {
  arc := arc102
  norm := norm1998
  time := time1998
  geometry := ⟨(17/25),(161131/200000),(47717/50000),(215301/250000)⟩
  tangent := ⟨149495,40209,96969⟩
}
theorem cell1998_valid : cell1998.Valid where
  arc := arc102_valid
  norm := norm1998_valid
  time := time1998_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1999 : CellCertificate := {
  arc := arc105
  norm := norm1999
  time := time1999
  geometry := ⟨(4/5),(855133/1000000),(94443/100000),(215129/250000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1999_valid : cell1999.Valid where
  arc := arc105_valid
  norm := norm1999_valid
  time := time1999_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

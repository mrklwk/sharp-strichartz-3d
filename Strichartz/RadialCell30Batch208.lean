module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch208
import all Strichartz.RadialEndpoint30NormBatch208
public import Strichartz.RadialAssembly30TimeBatch208
import all Strichartz.RadialAssembly30TimeBatch208

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2080 : CellCertificate := {
  arc := arc082
  norm := norm2080
  time := time2080
  geometry := ⟨(23/40),(769343/1000000),(963207/1000000),(428599/500000)⟩
  tangent := ⟨148438,39655,97432⟩
}
theorem cell2080_valid : cell2080.Valid where
  arc := arc082_valid
  norm := norm2080_valid
  time := time2080_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2081 : CellCertificate := {
  arc := arc087
  norm := norm2081
  time := time2081
  geometry := ⟨(47/80),(769343/1000000),(963207/1000000),(428599/500000)⟩
  tangent := ⟨148438,39655,97432⟩
}
theorem cell2081_valid : cell2081.Valid where
  arc := arc087_valid
  norm := norm2081_valid
  time := time2081_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2082 : CellCertificate := {
  arc := arc091
  norm := norm2082
  time := time2082
  geometry := ⟨(3/5),(769343/1000000),(963207/1000000),(428599/500000)⟩
  tangent := ⟨148438,39655,97432⟩
}
theorem cell2082_valid : cell2082.Valid where
  arc := arc091_valid
  norm := norm2082_valid
  time := time2082_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2083 : CellCertificate := {
  arc := arc095
  norm := norm2083
  time := time2083
  geometry := ⟨(31/50),(100229/125000),(239443/250000),(853727/1000000)⟩
  tangent := ⟨148936,39916,97213⟩
}
theorem cell2083_valid : cell2083.Valid where
  arc := arc095_valid
  norm := norm2083_valid
  time := time2083_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2084 : CellCertificate := {
  arc := arc100
  norm := norm2084
  time := time2084
  geometry := ⟨(16/25),(100229/125000),(239443/250000),(853727/1000000)⟩
  tangent := ⟨148936,39916,97213⟩
}
theorem cell2084_valid : cell2084.Valid where
  arc := arc100_valid
  norm := norm2084_valid
  time := time2084_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2085 : CellCertificate := {
  arc := arc102
  norm := norm2085
  time := time2085
  geometry := ⟨(17/25),(100229/125000),(239443/250000),(853727/1000000)⟩
  tangent := ⟨148936,39916,97213⟩
}
theorem cell2085_valid : cell2085.Valid where
  arc := arc102_valid
  norm := norm2085_valid
  time := time2085_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2086 : CellCertificate := {
  arc := arc105
  norm := norm2086
  time := time2086
  geometry := ⟨(4/5),(171303/200000),(947997/1000000),(53319/62500)⟩
  tangent := ⟨148942,39919,97211⟩
}
theorem cell2086_valid : cell2086.Valid where
  arc := arc105_valid
  norm := norm2086_valid
  time := time2086_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2087 : CellCertificate := {
  arc := arc107
  norm := norm2087
  time := time2087
  geometry := ⟨1,(69/100),(933223/1000000),(42933/50000)⟩
  tangent := ⟨149534,40230,96951⟩
}
theorem cell2087_valid : cell2087.Valid where
  arc := arc107_valid
  norm := norm2087_valid
  time := time2087_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2088 : CellCertificate := {
  arc := arc000
  norm := norm2088
  time := time2088
  geometry := ⟨(41/200),(544541/1000000),(967699/1000000),(869649/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell2088_valid : cell2088.Valid where
  arc := arc000_valid
  norm := norm2088_valid
  time := time2088_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2089 : CellCertificate := {
  arc := arc004
  norm := norm2089
  time := time2089
  geometry := ⟨(123/400),(544541/1000000),(967699/1000000),(869649/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell2089_valid : cell2089.Valid where
  arc := arc004_valid
  norm := norm2089_valid
  time := time2089_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

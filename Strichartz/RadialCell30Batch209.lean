module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch209
import all Strichartz.RadialEndpoint30NormBatch209
public import Strichartz.RadialAssembly30TimeBatch209
import all Strichartz.RadialAssembly30TimeBatch209

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2090 : CellCertificate := {
  arc := arc005
  norm := norm2090
  time := time2090
  geometry := ⟨(287/800),(544541/1000000),(967699/1000000),(869649/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell2090_valid : cell2090.Valid where
  arc := arc005_valid
  norm := norm2090_valid
  time := time2090_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2091 : CellCertificate := {
  arc := arc006
  norm := norm2091
  time := time2091
  geometry := ⟨(38437/100000),(544541/1000000),(967699/1000000),(869649/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell2091_valid : cell2091.Valid where
  arc := arc006_valid
  norm := norm2091_valid
  time := time2091_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2092 : CellCertificate := {
  arc := arc007
  norm := norm2092
  time := time2092
  geometry := ⟨(41/100),(544541/1000000),(967699/1000000),(869649/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell2092_valid : cell2092.Valid where
  arc := arc007_valid
  norm := norm2092_valid
  time := time2092_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2093 : CellCertificate := {
  arc := arc009
  norm := norm2093
  time := time2093
  geometry := ⟨(169/400),(657133/1000000),(969829/1000000),(873171/1000000)⟩
  tangent := ⟨146061,38416,98490⟩
}
theorem cell2093_valid : cell2093.Valid where
  arc := arc009_valid
  norm := norm2093_valid
  time := time2093_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2094 : CellCertificate := {
  arc := arc010
  norm := norm2094
  time := time2094
  geometry := ⟨(87/200),(657133/1000000),(969829/1000000),(873171/1000000)⟩
  tangent := ⟨146061,38416,98490⟩
}
theorem cell2094_valid : cell2094.Valid where
  arc := arc010_valid
  norm := norm2094_valid
  time := time2094_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2095 : CellCertificate := {
  arc := arc012
  norm := norm2095
  time := time2095
  geometry := ⟨(353/800),(657133/1000000),(969829/1000000),(873171/1000000)⟩
  tangent := ⟨146061,38416,98490⟩
}
theorem cell2095_valid : cell2095.Valid where
  arc := arc012_valid
  norm := norm2095_valid
  time := time2095_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2096 : CellCertificate := {
  arc := arc013
  norm := norm2096
  time := time2096
  geometry := ⟨(179/400),(657133/1000000),(969829/1000000),(873171/1000000)⟩
  tangent := ⟨146061,38416,98490⟩
}
theorem cell2096_valid : cell2096.Valid where
  arc := arc013_valid
  norm := norm2096_valid
  time := time2096_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2097 : CellCertificate := {
  arc := arc014
  norm := norm2097
  time := time2097
  geometry := ⟨(363/800),(657133/1000000),(969829/1000000),(873171/1000000)⟩
  tangent := ⟨146061,38416,98490⟩
}
theorem cell2097_valid : cell2097.Valid where
  arc := arc014_valid
  norm := norm2097_valid
  time := time2097_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2098 : CellCertificate := {
  arc := arc015
  norm := norm2098
  time := time2098
  geometry := ⟨(45687/100000),(657133/1000000),(969829/1000000),(873171/1000000)⟩
  tangent := ⟨146061,38416,98490⟩
}
theorem cell2098_valid : cell2098.Valid where
  arc := arc015_valid
  norm := norm2098_valid
  time := time2098_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2099 : CellCertificate := {
  arc := arc016
  norm := norm2099
  time := time2099
  geometry := ⟨(23/50),(657133/1000000),(969829/1000000),(873171/1000000)⟩
  tangent := ⟨146061,38416,98490⟩
}
theorem cell2099_valid : cell2099.Valid where
  arc := arc016_valid
  norm := norm2099_valid
  time := time2099_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

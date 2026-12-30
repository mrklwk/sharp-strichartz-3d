module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch198
import all Strichartz.RadialEndpoint30NormBatch198
public import Strichartz.RadialAssembly30TimeBatch198
import all Strichartz.RadialAssembly30TimeBatch198

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1980 : CellCertificate := {
  arc := arc031
  norm := norm1980
  time := time1980
  geometry := ⟨(50937/100000),(751743/1000000),(481539/500000),(869189/1000000)⟩
  tangent := ⟨148908,39902,97224⟩
}
theorem cell1980_valid : cell1980.Valid where
  arc := arc031_valid
  norm := norm1980_valid
  time := time1980_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1981 : CellCertificate := {
  arc := arc033
  norm := norm1981
  time := time1981
  geometry := ⟨(41/80),(751743/1000000),(481539/500000),(869189/1000000)⟩
  tangent := ⟨148908,39902,97224⟩
}
theorem cell1981_valid : cell1981.Valid where
  arc := arc033_valid
  norm := norm1981_valid
  time := time1981_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1982 : CellCertificate := {
  arc := arc035
  norm := norm1982
  time := time1982
  geometry := ⟨(25781/50000),(751743/1000000),(481539/500000),(869189/1000000)⟩
  tangent := ⟨148908,39902,97224⟩
}
theorem cell1982_valid : cell1982.Valid where
  arc := arc035_valid
  norm := norm1982_valid
  time := time1982_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1983 : CellCertificate := {
  arc := arc036
  norm := norm1983
  time := time1983
  geometry := ⟨(83/160),(751743/1000000),(481539/500000),(869189/1000000)⟩
  tangent := ⟨148908,39902,97224⟩
}
theorem cell1983_valid : cell1983.Valid where
  arc := arc036_valid
  norm := norm1983_valid
  time := time1983_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1984 : CellCertificate := {
  arc := arc037
  norm := norm1984
  time := time1984
  geometry := ⟨(21/40),(751743/1000000),(481539/500000),(869189/1000000)⟩
  tangent := ⟨148908,39902,97224⟩
}
theorem cell1984_valid : cell1984.Valid where
  arc := arc037_valid
  norm := norm1984_valid
  time := time1984_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1985 : CellCertificate := {
  arc := arc039
  norm := norm1985
  time := time1985
  geometry := ⟨(17/32),(751743/1000000),(481539/500000),(869189/1000000)⟩
  tangent := ⟨148908,39902,97224⟩
}
theorem cell1985_valid : cell1985.Valid where
  arc := arc039_valid
  norm := norm1985_valid
  time := time1985_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1986 : CellCertificate := {
  arc := arc043
  norm := norm1986
  time := time1986
  geometry := ⟨(43/80),(751743/1000000),(481539/500000),(869189/1000000)⟩
  tangent := ⟨148908,39902,97224⟩
}
theorem cell1986_valid : cell1986.Valid where
  arc := arc043_valid
  norm := norm1986_valid
  time := time1986_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1987 : CellCertificate := {
  arc := arc047
  norm := norm1987
  time := time1987
  geometry := ⟨(27031/50000),(751743/1000000),(481539/500000),(869189/1000000)⟩
  tangent := ⟨148908,39902,97224⟩
}
theorem cell1987_valid : cell1987.Valid where
  arc := arc047_valid
  norm := norm1987_valid
  time := time1987_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1988 : CellCertificate := {
  arc := arc049
  norm := norm1988
  time := time1988
  geometry := ⟨(87/160),(751743/1000000),(481539/500000),(869189/1000000)⟩
  tangent := ⟨148908,39902,97224⟩
}
theorem cell1988_valid : cell1988.Valid where
  arc := arc049_valid
  norm := norm1988_valid
  time := time1988_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1989 : CellCertificate := {
  arc := arc053
  norm := norm1989
  time := time1989
  geometry := ⟨(54687/100000),(751743/1000000),(481539/500000),(869189/1000000)⟩
  tangent := ⟨148908,39902,97224⟩
}
theorem cell1989_valid : cell1989.Valid where
  arc := arc053_valid
  norm := norm1989_valid
  time := time1989_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch173
import all Strichartz.RadialEndpoint30NormBatch173
public import Strichartz.RadialAssembly30TimeBatch173
import all Strichartz.RadialAssembly30TimeBatch173

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1730 : CellCertificate := {
  arc := arc087
  norm := norm1730
  time := time1730
  geometry := ⟨(47/80),(395249/500000),(475441/500000),(175971/200000)⟩
  tangent := ⟨147756,39299,97732⟩
}
theorem cell1730_valid : cell1730.Valid where
  arc := arc087_valid
  norm := norm1730_valid
  time := time1730_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1731 : CellCertificate := {
  arc := arc091
  norm := norm1731
  time := time1731
  geometry := ⟨(3/5),(395249/500000),(475441/500000),(175971/200000)⟩
  tangent := ⟨147756,39299,97732⟩
}
theorem cell1731_valid : cell1731.Valid where
  arc := arc091_valid
  norm := norm1731_valid
  time := time1731_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1732 : CellCertificate := {
  arc := arc095
  norm := norm1732
  time := time1732
  geometry := ⟨(31/50),(40829/50000),(945471/1000000),(109549/125000)⟩
  tangent := ⟨148307,39587,97489⟩
}
theorem cell1732_valid : cell1732.Valid where
  arc := arc095_valid
  norm := norm1732_valid
  time := time1732_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1733 : CellCertificate := {
  arc := arc100
  norm := norm1733
  time := time1733
  geometry := ⟨(16/25),(40829/50000),(945471/1000000),(109549/125000)⟩
  tangent := ⟨148307,39587,97489⟩
}
theorem cell1733_valid : cell1733.Valid where
  arc := arc100_valid
  norm := norm1733_valid
  time := time1733_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1734 : CellCertificate := {
  arc := arc102
  norm := norm1734
  time := time1734
  geometry := ⟨(17/25),(40829/50000),(945471/1000000),(109549/125000)⟩
  tangent := ⟨148307,39587,97489⟩
}
theorem cell1734_valid : cell1734.Valid where
  arc := arc102_valid
  norm := norm1734_valid
  time := time1734_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1735 : CellCertificate := {
  arc := arc105
  norm := norm1735
  time := time1735
  geometry := ⟨(4/5),(854179/1000000),(187411/200000),(87133/100000)⟩
  tangent := ⟨147140,38977,98007⟩
}
theorem cell1735_valid : cell1735.Valid where
  arc := arc105_valid
  norm := norm1735_valid
  time := time1735_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1736 : CellCertificate := {
  arc := arc107
  norm := norm1736
  time := time1736
  geometry := ⟨1,(69/100),(928911/1000000),(21479/25000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1736_valid : cell1736.Valid where
  arc := arc107_valid
  norm := norm1736_valid
  time := time1736_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1737 : CellCertificate := {
  arc := arc000
  norm := norm1737
  time := time1737
  geometry := ⟨(41/800),(574713/1000000),(963861/1000000),(876127/1000000)⟩
  tangent := ⟨135642,33095,103460⟩
}
theorem cell1737_valid : cell1737.Valid where
  arc := arc000_valid
  norm := norm1737_valid
  time := time1737_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1738 : CellCertificate := {
  arc := arc002
  norm := norm1738
  time := time1738
  geometry := ⟨(41/400),(574713/1000000),(963861/1000000),(876127/1000000)⟩
  tangent := ⟨135642,33095,103460⟩
}
theorem cell1738_valid : cell1738.Valid where
  arc := arc002_valid
  norm := norm1738_valid
  time := time1738_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1739 : CellCertificate := {
  arc := arc003
  norm := norm1739
  time := time1739
  geometry := ⟨(41/200),(574713/1000000),(963861/1000000),(876127/1000000)⟩
  tangent := ⟨135642,33095,103460⟩
}
theorem cell1739_valid : cell1739.Valid where
  arc := arc003_valid
  norm := norm1739_valid
  time := time1739_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

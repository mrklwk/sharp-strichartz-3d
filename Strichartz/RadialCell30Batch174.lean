module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch174
import all Strichartz.RadialEndpoint30NormBatch174
public import Strichartz.RadialAssembly30TimeBatch174
import all Strichartz.RadialAssembly30TimeBatch174

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1740 : CellCertificate := {
  arc := arc004
  norm := norm1740
  time := time1740
  geometry := ⟨(123/400),(574713/1000000),(963861/1000000),(876127/1000000)⟩
  tangent := ⟨135642,33095,103460⟩
}
theorem cell1740_valid : cell1740.Valid where
  arc := arc004_valid
  norm := norm1740_valid
  time := time1740_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1741 : CellCertificate := {
  arc := arc005
  norm := norm1741
  time := time1741
  geometry := ⟨(287/800),(574713/1000000),(963861/1000000),(876127/1000000)⟩
  tangent := ⟨135642,33095,103460⟩
}
theorem cell1741_valid : cell1741.Valid where
  arc := arc005_valid
  norm := norm1741_valid
  time := time1741_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1742 : CellCertificate := {
  arc := arc006
  norm := norm1742
  time := time1742
  geometry := ⟨(41/100),(574713/1000000),(963861/1000000),(876127/1000000)⟩
  tangent := ⟨135642,33095,103460⟩
}
theorem cell1742_valid : cell1742.Valid where
  arc := arc006_valid
  norm := norm1742_valid
  time := time1742_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1743 : CellCertificate := {
  arc := arc009
  norm := norm1743
  time := time1743
  geometry := ⟨(87/200),(646871/1000000),(962317/1000000),(880693/1000000)⟩
  tangent := ⟨141771,36200,100472⟩
}
theorem cell1743_valid : cell1743.Valid where
  arc := arc009_valid
  norm := norm1743_valid
  time := time1743_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1744 : CellCertificate := {
  arc := arc012
  norm := norm1744
  time := time1744
  geometry := ⟨(179/400),(646871/1000000),(962317/1000000),(880693/1000000)⟩
  tangent := ⟨141771,36200,100472⟩
}
theorem cell1744_valid : cell1744.Valid where
  arc := arc012_valid
  norm := norm1744_valid
  time := time1744_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1745 : CellCertificate := {
  arc := arc014
  norm := norm1745
  time := time1745
  geometry := ⟨(23/50),(646871/1000000),(962317/1000000),(880693/1000000)⟩
  tangent := ⟨141771,36200,100472⟩
}
theorem cell1745_valid : cell1745.Valid where
  arc := arc014_valid
  norm := norm1745_valid
  time := time1745_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1746 : CellCertificate := {
  arc := arc017
  norm := norm1746
  time := time1746
  geometry := ⟨(47/100),(145841/200000),(239657/250000),(884153/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell1746_valid : cell1746.Valid where
  arc := arc017_valid
  norm := norm1746_valid
  time := time1746_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1747 : CellCertificate := {
  arc := arc019
  norm := norm1747
  time := time1747
  geometry := ⟨(12/25),(145841/200000),(239657/250000),(884153/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell1747_valid : cell1747.Valid where
  arc := arc019_valid
  norm := norm1747_valid
  time := time1747_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1748 : CellCertificate := {
  arc := arc021
  norm := norm1748
  time := time1748
  geometry := ⟨(97/200),(145841/200000),(239657/250000),(884153/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell1748_valid : cell1748.Valid where
  arc := arc021_valid
  norm := norm1748_valid
  time := time1748_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1749 : CellCertificate := {
  arc := arc022
  norm := norm1749
  time := time1749
  geometry := ⟨(49/100),(145841/200000),(239657/250000),(884153/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell1749_valid : cell1749.Valid where
  arc := arc022_valid
  norm := norm1749_valid
  time := time1749_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

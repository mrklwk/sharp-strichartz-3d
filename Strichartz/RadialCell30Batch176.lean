module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch176
import all Strichartz.RadialEndpoint30NormBatch176
public import Strichartz.RadialAssembly30TimeBatch176
import all Strichartz.RadialAssembly30TimeBatch176

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1760 : CellCertificate := {
  arc := arc059
  norm := norm1760
  time := time1760
  geometry := ⟨(11/20),(767749/1000000),(954441/1000000),(176897/200000)⟩
  tangent := ⟨148325,39596,97482⟩
}
theorem cell1760_valid : cell1760.Valid where
  arc := arc059_valid
  norm := norm1760_valid
  time := time1760_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1761 : CellCertificate := {
  arc := arc069
  norm := norm1761
  time := time1761
  geometry := ⟨(89/160),(791667/1000000),(118847/125000),(176237/200000)⟩
  tangent := ⟨148939,39918,97211⟩
}
theorem cell1761_valid : cell1761.Valid where
  arc := arc069_valid
  norm := norm1761_valid
  time := time1761_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1762 : CellCertificate := {
  arc := arc078
  norm := norm1762
  time := time1762
  geometry := ⟨(9/16),(791667/1000000),(118847/125000),(176237/200000)⟩
  tangent := ⟨148939,39918,97211⟩
}
theorem cell1762_valid : cell1762.Valid where
  arc := arc078_valid
  norm := norm1762_valid
  time := time1762_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1763 : CellCertificate := {
  arc := arc082
  norm := norm1763
  time := time1763
  geometry := ⟨(23/40),(791667/1000000),(118847/125000),(176237/200000)⟩
  tangent := ⟨148939,39918,97211⟩
}
theorem cell1763_valid : cell1763.Valid where
  arc := arc082_valid
  norm := norm1763_valid
  time := time1763_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1764 : CellCertificate := {
  arc := arc087
  norm := norm1764
  time := time1764
  geometry := ⟨(47/80),(791667/1000000),(118847/125000),(176237/200000)⟩
  tangent := ⟨148939,39918,97211⟩
}
theorem cell1764_valid : cell1764.Valid where
  arc := arc087_valid
  norm := norm1764_valid
  time := time1764_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1765 : CellCertificate := {
  arc := arc091
  norm := norm1765
  time := time1765
  geometry := ⟨(3/5),(791667/1000000),(118847/125000),(176237/200000)⟩
  tangent := ⟨148939,39918,97211⟩
}
theorem cell1765_valid : cell1765.Valid where
  arc := arc091_valid
  norm := norm1765_valid
  time := time1765_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1766 : CellCertificate := {
  arc := arc095
  norm := norm1766
  time := time1766
  geometry := ⟨(31/50),(40883/50000),(472683/500000),(43887/50000)⟩
  tangent := ⟨149525,40225,96956⟩
}
theorem cell1766_valid : cell1766.Valid where
  arc := arc095_valid
  norm := norm1766_valid
  time := time1766_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1767 : CellCertificate := {
  arc := arc100
  norm := norm1767
  time := time1767
  geometry := ⟨(16/25),(40883/50000),(472683/500000),(43887/50000)⟩
  tangent := ⟨149525,40225,96956⟩
}
theorem cell1767_valid : cell1767.Valid where
  arc := arc100_valid
  norm := norm1767_valid
  time := time1767_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1768 : CellCertificate := {
  arc := arc102
  norm := norm1768
  time := time1768
  geometry := ⟨(17/25),(40883/50000),(472683/500000),(43887/50000)⟩
  tangent := ⟨149525,40225,96956⟩
}
theorem cell1768_valid : cell1768.Valid where
  arc := arc102_valid
  norm := norm1768_valid
  time := time1768_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1769 : CellCertificate := {
  arc := arc105
  norm := norm1769
  time := time1769
  geometry := ⟨(4/5),(854851/1000000),(937137/1000000),(872229/1000000)⟩
  tangent := ⟨148172,39516,97549⟩
}
theorem cell1769_valid : cell1769.Valid where
  arc := arc105_valid
  norm := norm1769_valid
  time := time1769_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

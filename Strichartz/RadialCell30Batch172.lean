module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch172
import all Strichartz.RadialEndpoint30NormBatch172
public import Strichartz.RadialAssembly30TimeBatch172
import all Strichartz.RadialAssembly30TimeBatch172

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1720 : CellCertificate := {
  arc := arc031
  norm := norm1720
  time := time1720
  geometry := ⟨(41/80),(191709/250000),(954403/1000000),(883601/1000000)⟩
  tangent := ⟨147170,38993,97993⟩
}
theorem cell1720_valid : cell1720.Valid where
  arc := arc031_valid
  norm := norm1720_valid
  time := time1720_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1721 : CellCertificate := {
  arc := arc035
  norm := norm1721
  time := time1721
  geometry := ⟨(83/160),(191709/250000),(954403/1000000),(883601/1000000)⟩
  tangent := ⟨147170,38993,97993⟩
}
theorem cell1721_valid : cell1721.Valid where
  arc := arc035_valid
  norm := norm1721_valid
  time := time1721_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1722 : CellCertificate := {
  arc := arc037
  norm := norm1722
  time := time1722
  geometry := ⟨(21/40),(191709/250000),(954403/1000000),(883601/1000000)⟩
  tangent := ⟨147170,38993,97993⟩
}
theorem cell1722_valid : cell1722.Valid where
  arc := arc037_valid
  norm := norm1722_valid
  time := time1722_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1723 : CellCertificate := {
  arc := arc039
  norm := norm1723
  time := time1723
  geometry := ⟨(17/32),(191709/250000),(954403/1000000),(883601/1000000)⟩
  tangent := ⟨147170,38993,97993⟩
}
theorem cell1723_valid : cell1723.Valid where
  arc := arc039_valid
  norm := norm1723_valid
  time := time1723_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1724 : CellCertificate := {
  arc := arc043
  norm := norm1724
  time := time1724
  geometry := ⟨(43/80),(191709/250000),(954403/1000000),(883601/1000000)⟩
  tangent := ⟨147170,38993,97993⟩
}
theorem cell1724_valid : cell1724.Valid where
  arc := arc043_valid
  norm := norm1724_valid
  time := time1724_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1725 : CellCertificate := {
  arc := arc047
  norm := norm1725
  time := time1725
  geometry := ⟨(87/160),(191709/250000),(954403/1000000),(883601/1000000)⟩
  tangent := ⟨147170,38993,97993⟩
}
theorem cell1725_valid : cell1725.Valid where
  arc := arc047_valid
  norm := norm1725_valid
  time := time1725_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1726 : CellCertificate := {
  arc := arc053
  norm := norm1726
  time := time1726
  geometry := ⟨(11/20),(191709/250000),(954403/1000000),(883601/1000000)⟩
  tangent := ⟨147170,38993,97993⟩
}
theorem cell1726_valid : cell1726.Valid where
  arc := arc053_valid
  norm := norm1726_valid
  time := time1726_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1727 : CellCertificate := {
  arc := arc069
  norm := norm1727
  time := time1727
  geometry := ⟨(89/160),(395249/500000),(475441/500000),(175971/200000)⟩
  tangent := ⟨147756,39299,97732⟩
}
theorem cell1727_valid : cell1727.Valid where
  arc := arc069_valid
  norm := norm1727_valid
  time := time1727_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1728 : CellCertificate := {
  arc := arc078
  norm := norm1728
  time := time1728
  geometry := ⟨(9/16),(395249/500000),(475441/500000),(175971/200000)⟩
  tangent := ⟨147756,39299,97732⟩
}
theorem cell1728_valid : cell1728.Valid where
  arc := arc078_valid
  norm := norm1728_valid
  time := time1728_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1729 : CellCertificate := {
  arc := arc082
  norm := norm1729
  time := time1729
  geometry := ⟨(23/40),(395249/500000),(475441/500000),(175971/200000)⟩
  tangent := ⟨147756,39299,97732⟩
}
theorem cell1729_valid : cell1729.Valid where
  arc := arc082_valid
  norm := norm1729_valid
  time := time1729_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

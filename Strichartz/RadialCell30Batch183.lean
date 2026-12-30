module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch183
import all Strichartz.RadialEndpoint30NormBatch183
public import Strichartz.RadialAssembly30TimeBatch183
import all Strichartz.RadialAssembly30TimeBatch183

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1830 : CellCertificate := {
  arc := arc053
  norm := norm1830
  time := time1830
  geometry := ⟨(11/20),(766199/1000000),(238947/250000),(220849/250000)⟩
  tangent := ⟨149537,40231,96951⟩
}
theorem cell1830_valid : cell1830.Valid where
  arc := arc053_valid
  norm := norm1830_valid
  time := time1830_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1831 : CellCertificate := {
  arc := arc069
  norm := norm1831
  time := time1831
  geometry := ⟨(89/160),(157787/200000),(59537/62500),(878787/1000000)⟩
  tangent := ⟨150137,40547,96689⟩
}
theorem cell1831_valid : cell1831.Valid where
  arc := arc069_valid
  norm := norm1831_valid
  time := time1831_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1832 : CellCertificate := {
  arc := arc078
  norm := norm1832
  time := time1832
  geometry := ⟨(9/16),(157787/200000),(59537/62500),(878787/1000000)⟩
  tangent := ⟨150137,40547,96689⟩
}
theorem cell1832_valid : cell1832.Valid where
  arc := arc078_valid
  norm := norm1832_valid
  time := time1832_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1833 : CellCertificate := {
  arc := arc082
  norm := norm1833
  time := time1833
  geometry := ⟨(23/40),(157787/200000),(59537/62500),(878787/1000000)⟩
  tangent := ⟨150137,40547,96689⟩
}
theorem cell1833_valid : cell1833.Valid where
  arc := arc082_valid
  norm := norm1833_valid
  time := time1833_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1834 : CellCertificate := {
  arc := arc087
  norm := norm1834
  time := time1834
  geometry := ⟨(47/80),(157787/200000),(59537/62500),(878787/1000000)⟩
  tangent := ⟨150137,40547,96689⟩
}
theorem cell1834_valid : cell1834.Valid where
  arc := arc087_valid
  norm := norm1834_valid
  time := time1834_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1835 : CellCertificate := {
  arc := arc091
  norm := norm1835
  time := time1835
  geometry := ⟨(3/5),(157787/200000),(59537/62500),(878787/1000000)⟩
  tangent := ⟨150137,40547,96689⟩
}
theorem cell1835_valid : cell1835.Valid where
  arc := arc091_valid
  norm := norm1835_valid
  time := time1835_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1836 : CellCertificate := {
  arc := arc095
  norm := norm1836
  time := time1836
  geometry := ⟨(31/50),(815579/1000000),(59201/62500),(437707/500000)⟩
  tangent := ⟨150162,40560,96679⟩
}
theorem cell1836_valid : cell1836.Valid where
  arc := arc095_valid
  norm := norm1836_valid
  time := time1836_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1837 : CellCertificate := {
  arc := arc100
  norm := norm1837
  time := time1837
  geometry := ⟨(16/25),(815579/1000000),(59201/62500),(437707/500000)⟩
  tangent := ⟨150162,40560,96679⟩
}
theorem cell1837_valid : cell1837.Valid where
  arc := arc100_valid
  norm := norm1837_valid
  time := time1837_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1838 : CellCertificate := {
  arc := arc102
  norm := norm1838
  time := time1838
  geometry := ⟨(17/25),(815579/1000000),(59201/62500),(437707/500000)⟩
  tangent := ⟨150162,40560,96679⟩
}
theorem cell1838_valid : cell1838.Valid where
  arc := arc102_valid
  norm := norm1838_valid
  time := time1838_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1839 : CellCertificate := {
  arc := arc105
  norm := norm1839
  time := time1839
  geometry := ⟨(4/5),(213887/250000),(37493/40000),(874099/1000000)⟩
  tangent := ⟨150157,40557,96682⟩
}
theorem cell1839_valid : cell1839.Valid where
  arc := arc105_valid
  norm := norm1839_valid
  time := time1839_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

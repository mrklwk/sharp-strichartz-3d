module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch170
import all Strichartz.RadialEndpoint30NormBatch170
public import Strichartz.RadialAssembly30TimeBatch170
import all Strichartz.RadialAssembly30TimeBatch170

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1700 : CellCertificate := {
  arc := arc100
  norm := norm1700
  time := time1700
  geometry := ⟨(16/25),(407799/500000),(945611/1000000),(875043/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell1700_valid : cell1700.Valid where
  arc := arc100_valid
  norm := norm1700_valid
  time := time1700_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1701 : CellCertificate := {
  arc := arc102
  norm := norm1701
  time := time1701
  geometry := ⟨(17/25),(407799/500000),(945611/1000000),(875043/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell1701_valid : cell1701.Valid where
  arc := arc102_valid
  norm := norm1701_valid
  time := time1701_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1702 : CellCertificate := {
  arc := arc105
  norm := norm1702
  time := time1702
  geometry := ⟨(4/5),(426893/500000),(936929/1000000),(217649/250000)⟩
  tangent := ⟨145693,38225,98656⟩
}
theorem cell1702_valid : cell1702.Valid where
  arc := arc105_valid
  norm := norm1702_valid
  time := time1702_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1703 : CellCertificate := {
  arc := arc107
  norm := norm1703
  time := time1703
  geometry := ⟨1,(69/100),(928679/1000000),(107333/125000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell1703_valid : cell1703.Valid where
  arc := arc107_valid
  norm := norm1703_valid
  time := time1703_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1704 : CellCertificate := {
  arc := arc000
  norm := norm1704
  time := time1704
  geometry := ⟨(41/800),(573051/1000000),(241007/250000),(874591/1000000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1704_valid : cell1704.Valid where
  arc := arc000_valid
  norm := norm1704_valid
  time := time1704_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1705 : CellCertificate := {
  arc := arc002
  norm := norm1705
  time := time1705
  geometry := ⟨(41/400),(573051/1000000),(241007/250000),(874591/1000000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1705_valid : cell1705.Valid where
  arc := arc002_valid
  norm := norm1705_valid
  time := time1705_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1706 : CellCertificate := {
  arc := arc003
  norm := norm1706
  time := time1706
  geometry := ⟨(41/200),(573051/1000000),(241007/250000),(874591/1000000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1706_valid : cell1706.Valid where
  arc := arc003_valid
  norm := norm1706_valid
  time := time1706_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1707 : CellCertificate := {
  arc := arc004
  norm := norm1707
  time := time1707
  geometry := ⟨(123/400),(573051/1000000),(241007/250000),(874591/1000000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1707_valid : cell1707.Valid where
  arc := arc004_valid
  norm := norm1707_valid
  time := time1707_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1708 : CellCertificate := {
  arc := arc005
  norm := norm1708
  time := time1708
  geometry := ⟨(287/800),(573051/1000000),(241007/250000),(874591/1000000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1708_valid : cell1708.Valid where
  arc := arc005_valid
  norm := norm1708_valid
  time := time1708_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1709 : CellCertificate := {
  arc := arc006
  norm := norm1709
  time := time1709
  geometry := ⟨(41/100),(573051/1000000),(241007/250000),(874591/1000000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1709_valid : cell1709.Valid where
  arc := arc006_valid
  norm := norm1709_valid
  time := time1709_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

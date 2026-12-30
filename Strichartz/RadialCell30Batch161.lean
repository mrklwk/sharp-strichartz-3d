module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch161
import all Strichartz.RadialEndpoint30NormBatch161
public import Strichartz.RadialAssembly30TimeBatch161
import all Strichartz.RadialAssembly30TimeBatch161

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1610 : CellCertificate := {
  arc := arc100
  norm := norm1610
  time := time1610
  geometry := ⟨(16/25),(6499/8000),(23649/25000),(871083/1000000)⟩
  tangent := ⟨141786,36208,100464⟩
}
theorem cell1610_valid : cell1610.Valid where
  arc := arc100_valid
  norm := norm1610_valid
  time := time1610_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1611 : CellCertificate := {
  arc := arc102
  norm := norm1611
  time := time1611
  geometry := ⟨(17/25),(6499/8000),(23649/25000),(871083/1000000)⟩
  tangent := ⟨141786,36208,100464⟩
}
theorem cell1611_valid : cell1611.Valid where
  arc := arc102_valid
  norm := norm1611_valid
  time := time1611_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1612 : CellCertificate := {
  arc := arc105
  norm := norm1612
  time := time1612
  geometry := ⟨(4/5),(17047/20000),(936571/1000000),(434109/500000)⟩
  tangent := ⟨141793,36211,100462⟩
}
theorem cell1612_valid : cell1612.Valid where
  arc := arc105_valid
  norm := norm1612_valid
  time := time1612_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1613 : CellCertificate := {
  arc := arc107
  norm := norm1613
  time := time1613
  geometry := ⟨1,(69/100),(116023/125000),(107059/125000)⟩
  tangent := ⟨135653,33101,103453⟩
}
theorem cell1613_valid : cell1613.Valid where
  arc := arc107_valid
  norm := norm1613_valid
  time := time1613_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1614 : CellCertificate := {
  arc := arc000
  norm := norm1614
  time := time1614
  geometry := ⟨(41/400),(70667/125000),(963763/1000000),(27241/31250)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1614_valid : cell1614.Valid where
  arc := arc000_valid
  norm := norm1614_valid
  time := time1614_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1615 : CellCertificate := {
  arc := arc003
  norm := norm1615
  time := time1615
  geometry := ⟨(41/200),(70667/125000),(963763/1000000),(27241/31250)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1615_valid : cell1615.Valid where
  arc := arc003_valid
  norm := norm1615_valid
  time := time1615_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1616 : CellCertificate := {
  arc := arc004
  norm := norm1616
  time := time1616
  geometry := ⟨(123/400),(70667/125000),(963763/1000000),(27241/31250)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1616_valid : cell1616.Valid where
  arc := arc004_valid
  norm := norm1616_valid
  time := time1616_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1617 : CellCertificate := {
  arc := arc005
  norm := norm1617
  time := time1617
  geometry := ⟨(287/800),(70667/125000),(963763/1000000),(27241/31250)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1617_valid : cell1617.Valid where
  arc := arc005_valid
  norm := norm1617_valid
  time := time1617_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1618 : CellCertificate := {
  arc := arc006
  norm := norm1618
  time := time1618
  geometry := ⟨(41/100),(70667/125000),(963763/1000000),(27241/31250)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1618_valid : cell1618.Valid where
  arc := arc006_valid
  norm := norm1618_valid
  time := time1618_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1619 : CellCertificate := {
  arc := arc009
  norm := norm1619
  time := time1619
  geometry := ⟨(87/200),(640099/1000000),(96189/100000),(877643/1000000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1619_valid : cell1619.Valid where
  arc := arc009_valid
  norm := norm1619_valid
  time := time1619_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

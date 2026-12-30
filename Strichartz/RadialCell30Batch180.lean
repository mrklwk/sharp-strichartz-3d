module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch180
import all Strichartz.RadialEndpoint30NormBatch180
public import Strichartz.RadialAssembly30TimeBatch180
import all Strichartz.RadialAssembly30TimeBatch180

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1800 : CellCertificate := {
  arc := arc087
  norm := norm1800
  time := time1800
  geometry := ⟨(47/80),(792547/1000000),(950771/1000000),(882219/1000000)⟩
  tangent := ⟨150140,40548,96689⟩
}
theorem cell1800_valid : cell1800.Valid where
  arc := arc087_valid
  norm := norm1800_valid
  time := time1800_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1801 : CellCertificate := {
  arc := arc091
  norm := norm1801
  time := time1801
  geometry := ⟨(3/5),(792547/1000000),(950771/1000000),(882219/1000000)⟩
  tangent := ⟨150140,40548,96689⟩
}
theorem cell1801_valid : cell1801.Valid where
  arc := arc091_valid
  norm := norm1801_valid
  time := time1801_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1802 : CellCertificate := {
  arc := arc095
  norm := norm1802
  time := time1802
  geometry := ⟨(31/50),(409241/500000),(472677/500000),(878841/1000000)⟩
  tangent := ⟨150690,40838,96451⟩
}
theorem cell1802_valid : cell1802.Valid where
  arc := arc095_valid
  norm := norm1802_valid
  time := time1802_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1803 : CellCertificate := {
  arc := arc100
  norm := norm1803
  time := time1803
  geometry := ⟨(16/25),(409241/500000),(472677/500000),(878841/1000000)⟩
  tangent := ⟨150690,40838,96451⟩
}
theorem cell1803_valid : cell1803.Valid where
  arc := arc100_valid
  norm := norm1803_valid
  time := time1803_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1804 : CellCertificate := {
  arc := arc102
  norm := norm1804
  time := time1804
  geometry := ⟨(17/25),(409241/500000),(472677/500000),(878841/1000000)⟩
  tangent := ⟨150690,40838,96451⟩
}
theorem cell1804_valid : cell1804.Valid where
  arc := arc102_valid
  norm := norm1804_valid
  time := time1804_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1805 : CellCertificate := {
  arc := arc105
  norm := norm1805
  time := time1805
  geometry := ⟨(4/5),(42759/50000),(937249/1000000),(873087/1000000)⟩
  tangent := ⟨149352,40134,97031⟩
}
theorem cell1805_valid : cell1805.Valid where
  arc := arc105_valid
  norm := norm1805_valid
  time := time1805_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1806 : CellCertificate := {
  arc := arc107
  norm := norm1806
  time := time1806
  geometry := ⟨1,(69/100),(185837/200000),(860711/1000000)⟩
  tangent := ⟨144288,37497,99297⟩
}
theorem cell1806_valid : cell1806.Valid where
  arc := arc107_valid
  norm := norm1806_valid
  time := time1806_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1807 : CellCertificate := {
  arc := arc000
  norm := norm1807
  time := time1807
  geometry := ⟨(41/200),(534451/1000000),(968661/1000000),(13404/15625)⟩
  tangent := ⟨131503,31042,105595⟩
}
theorem cell1807_valid : cell1807.Valid where
  arc := arc000_valid
  norm := norm1807_valid
  time := time1807_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1808 : CellCertificate := {
  arc := arc004
  norm := norm1808
  time := time1808
  geometry := ⟨(123/400),(534451/1000000),(968661/1000000),(13404/15625)⟩
  tangent := ⟨131503,31042,105595⟩
}
theorem cell1808_valid : cell1808.Valid where
  arc := arc004_valid
  norm := norm1808_valid
  time := time1808_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1809 : CellCertificate := {
  arc := arc005
  norm := norm1809
  time := time1809
  geometry := ⟨(287/800),(534451/1000000),(968661/1000000),(13404/15625)⟩
  tangent := ⟨131503,31042,105595⟩
}
theorem cell1809_valid : cell1809.Valid where
  arc := arc005_valid
  norm := norm1809_valid
  time := time1809_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

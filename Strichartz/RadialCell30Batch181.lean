module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch181
import all Strichartz.RadialEndpoint30NormBatch181
public import Strichartz.RadialAssembly30TimeBatch181
import all Strichartz.RadialAssembly30TimeBatch181

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1810 : CellCertificate := {
  arc := arc006
  norm := norm1810
  time := time1810
  geometry := ⟨(41/100),(534451/1000000),(968661/1000000),(13404/15625)⟩
  tangent := ⟨131503,31042,105595⟩
}
theorem cell1810_valid : cell1810.Valid where
  arc := arc006_valid
  norm := norm1810_valid
  time := time1810_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1811 : CellCertificate := {
  arc := arc009
  norm := norm1811
  time := time1811
  geometry := ⟨(169/400),(325441/500000),(481173/500000),(220729/250000)⟩
  tangent := ⟨143587,37135,99621⟩
}
theorem cell1811_valid : cell1811.Valid where
  arc := arc009_valid
  norm := norm1811_valid
  time := time1811_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1812 : CellCertificate := {
  arc := arc010
  norm := norm1812
  time := time1812
  geometry := ⟨(87/200),(325441/500000),(481173/500000),(220729/250000)⟩
  tangent := ⟨143587,37135,99621⟩
}
theorem cell1812_valid : cell1812.Valid where
  arc := arc010_valid
  norm := norm1812_valid
  time := time1812_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1813 : CellCertificate := {
  arc := arc012
  norm := norm1813
  time := time1813
  geometry := ⟨(179/400),(325441/500000),(481173/500000),(220729/250000)⟩
  tangent := ⟨143587,37135,99621⟩
}
theorem cell1813_valid : cell1813.Valid where
  arc := arc012_valid
  norm := norm1813_valid
  time := time1813_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1814 : CellCertificate := {
  arc := arc014
  norm := norm1814
  time := time1814
  geometry := ⟨(363/800),(325441/500000),(481173/500000),(220729/250000)⟩
  tangent := ⟨143587,37135,99621⟩
}
theorem cell1814_valid : cell1814.Valid where
  arc := arc014_valid
  norm := norm1814_valid
  time := time1814_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1815 : CellCertificate := {
  arc := arc015
  norm := norm1815
  time := time1815
  geometry := ⟨(23/50),(325441/500000),(481173/500000),(220729/250000)⟩
  tangent := ⟨143587,37135,99621⟩
}
theorem cell1815_valid : cell1815.Valid where
  arc := arc015_valid
  norm := norm1815_valid
  time := time1815_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1816 : CellCertificate := {
  arc := arc017
  norm := norm1816
  time := time1816
  geometry := ⟨(47/100),(731713/1000000),(239679/250000),(886107/1000000)⟩
  tangent := ⟨148276,39571,97502⟩
}
theorem cell1816_valid : cell1816.Valid where
  arc := arc017_valid
  norm := norm1816_valid
  time := time1816_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1817 : CellCertificate := {
  arc := arc019
  norm := norm1817
  time := time1817
  geometry := ⟨(19/40),(731713/1000000),(239679/250000),(886107/1000000)⟩
  tangent := ⟨148276,39571,97502⟩
}
theorem cell1817_valid : cell1817.Valid where
  arc := arc019_valid
  norm := norm1817_valid
  time := time1817_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1818 : CellCertificate := {
  arc := arc020
  norm := norm1818
  time := time1818
  geometry := ⟨(12/25),(731713/1000000),(239679/250000),(886107/1000000)⟩
  tangent := ⟨148276,39571,97502⟩
}
theorem cell1818_valid : cell1818.Valid where
  arc := arc020_valid
  norm := norm1818_valid
  time := time1818_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1819 : CellCertificate := {
  arc := arc021
  norm := norm1819
  time := time1819
  geometry := ⟨(97/200),(731713/1000000),(239679/250000),(886107/1000000)⟩
  tangent := ⟨148276,39571,97502⟩
}
theorem cell1819_valid : cell1819.Valid where
  arc := arc021_valid
  norm := norm1819_valid
  time := time1819_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

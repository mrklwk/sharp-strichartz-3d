module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch178
import all Strichartz.RadialEndpoint30NormBatch178
public import Strichartz.RadialAssembly30TimeBatch178
import all Strichartz.RadialAssembly30TimeBatch178

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1780 : CellCertificate := {
  arc := arc014
  norm := norm1780
  time := time1780
  geometry := ⟨(363/800),(648747/1000000),(481099/500000),(441119/500000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1780_valid : cell1780.Valid where
  arc := arc014_valid
  norm := norm1780_valid
  time := time1780_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1781 : CellCertificate := {
  arc := arc015
  norm := norm1781
  time := time1781
  geometry := ⟨(23/50),(648747/1000000),(481099/500000),(441119/500000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1781_valid : cell1781.Valid where
  arc := arc015_valid
  norm := norm1781_valid
  time := time1781_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1782 : CellCertificate := {
  arc := arc017
  norm := norm1782
  time := time1782
  geometry := ⟨(47/100),(730383/1000000),(958671/1000000),(885149/1000000)⟩
  tangent := ⟨147143,38979,98005⟩
}
theorem cell1782_valid : cell1782.Valid where
  arc := arc017_valid
  norm := norm1782_valid
  time := time1782_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1783 : CellCertificate := {
  arc := arc019
  norm := norm1783
  time := time1783
  geometry := ⟨(12/25),(730383/1000000),(958671/1000000),(885149/1000000)⟩
  tangent := ⟨147143,38979,98005⟩
}
theorem cell1783_valid : cell1783.Valid where
  arc := arc019_valid
  norm := norm1783_valid
  time := time1783_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1784 : CellCertificate := {
  arc := arc021
  norm := norm1784
  time := time1784
  geometry := ⟨(97/200),(730383/1000000),(958671/1000000),(885149/1000000)⟩
  tangent := ⟨147143,38979,98005⟩
}
theorem cell1784_valid : cell1784.Valid where
  arc := arc021_valid
  norm := norm1784_valid
  time := time1784_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1785 : CellCertificate := {
  arc := arc022
  norm := norm1785
  time := time1785
  geometry := ⟨(49/100),(730383/1000000),(958671/1000000),(885149/1000000)⟩
  tangent := ⟨147143,38979,98005⟩
}
theorem cell1785_valid : cell1785.Valid where
  arc := arc022_valid
  norm := norm1785_valid
  time := time1785_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1786 : CellCertificate := {
  arc := arc023
  norm := norm1786
  time := time1786
  geometry := ⟨(99/200),(730383/1000000),(958671/1000000),(885149/1000000)⟩
  tangent := ⟨147143,38979,98005⟩
}
theorem cell1786_valid : cell1786.Valid where
  arc := arc023_valid
  norm := norm1786_valid
  time := time1786_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1787 : CellCertificate := {
  arc := arc025
  norm := norm1787
  time := time1787
  geometry := ⟨(1/2),(730383/1000000),(958671/1000000),(885149/1000000)⟩
  tangent := ⟨147143,38979,98005⟩
}
theorem cell1787_valid : cell1787.Valid where
  arc := arc025_valid
  norm := norm1787_valid
  time := time1787_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1788 : CellCertificate := {
  arc := arc027
  norm := norm1788
  time := time1788
  geometry := ⟨(81/160),(768551/1000000),(238629/250000),(2767/3125)⟩
  tangent := ⟨149539,40232,96950⟩
}
theorem cell1788_valid : cell1788.Valid where
  arc := arc027_valid
  norm := norm1788_valid
  time := time1788_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1789 : CellCertificate := {
  arc := arc031
  norm := norm1789
  time := time1789
  geometry := ⟨(41/80),(768551/1000000),(238629/250000),(2767/3125)⟩
  tangent := ⟨149539,40232,96950⟩
}
theorem cell1789_valid : cell1789.Valid where
  arc := arc031_valid
  norm := norm1789_valid
  time := time1789_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

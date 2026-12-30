module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch177
import all Strichartz.RadialEndpoint30NormBatch177
public import Strichartz.RadialAssembly30TimeBatch177
import all Strichartz.RadialAssembly30TimeBatch177

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1770 : CellCertificate := {
  arc := arc107
  norm := norm1770
  time := time1770
  geometry := ⟨1,(69/100),(929043/1000000),(8599/10000)⟩
  tangent := ⟨143070,36869,99860⟩
}
theorem cell1770_valid : cell1770.Valid where
  arc := arc107_valid
  norm := norm1770_valid
  time := time1770_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1771 : CellCertificate := {
  arc := arc000
  norm := norm1771
  time := time1771
  geometry := ⟨(1281/50000),(577009/1000000),(964093/1000000),(876933/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1771_valid : cell1771.Valid where
  arc := arc000_valid
  norm := norm1771_valid
  time := time1771_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1772 : CellCertificate := {
  arc := arc001
  norm := norm1772
  time := time1772
  geometry := ⟨(41/800),(577009/1000000),(964093/1000000),(876933/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1772_valid : cell1772.Valid where
  arc := arc001_valid
  norm := norm1772_valid
  time := time1772_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1773 : CellCertificate := {
  arc := arc002
  norm := norm1773
  time := time1773
  geometry := ⟨(41/400),(577009/1000000),(964093/1000000),(876933/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1773_valid : cell1773.Valid where
  arc := arc002_valid
  norm := norm1773_valid
  time := time1773_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1774 : CellCertificate := {
  arc := arc003
  norm := norm1774
  time := time1774
  geometry := ⟨(41/200),(577009/1000000),(964093/1000000),(876933/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1774_valid : cell1774.Valid where
  arc := arc003_valid
  norm := norm1774_valid
  time := time1774_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1775 : CellCertificate := {
  arc := arc004
  norm := norm1775
  time := time1775
  geometry := ⟨(123/400),(577009/1000000),(964093/1000000),(876933/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1775_valid : cell1775.Valid where
  arc := arc004_valid
  norm := norm1775_valid
  time := time1775_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1776 : CellCertificate := {
  arc := arc005
  norm := norm1776
  time := time1776
  geometry := ⟨(287/800),(577009/1000000),(964093/1000000),(876933/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1776_valid : cell1776.Valid where
  arc := arc005_valid
  norm := norm1776_valid
  time := time1776_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1777 : CellCertificate := {
  arc := arc006
  norm := norm1777
  time := time1777
  geometry := ⟨(41/100),(577009/1000000),(964093/1000000),(876933/1000000)⟩
  tangent := ⟨137663,34111,102452⟩
}
theorem cell1777_valid : cell1777.Valid where
  arc := arc006_valid
  norm := norm1777_valid
  time := time1777_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1778 : CellCertificate := {
  arc := arc009
  norm := norm1778
  time := time1778
  geometry := ⟨(87/200),(648747/1000000),(481099/500000),(441119/500000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1778_valid : cell1778.Valid where
  arc := arc009_valid
  norm := norm1778_valid
  time := time1778_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1779 : CellCertificate := {
  arc := arc012
  norm := norm1779
  time := time1779
  geometry := ⟨(179/400),(648747/1000000),(481099/500000),(441119/500000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell1779_valid : cell1779.Valid where
  arc := arc012_valid
  norm := norm1779_valid
  time := time1779_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch078
import all Strichartz.RadialEndpoint30NormBatch078
public import Strichartz.RadialAssembly30TimeBatch078
import all Strichartz.RadialAssembly30TimeBatch078

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0780 : CellCertificate := {
  arc := arc106
  norm := norm0780
  time := time0780
  geometry := ⟨(4/5),(848991/1000000),(944323/1000000),(84617/100000)⟩
  tangent := ⟨118633,24922,112934⟩
}
theorem cell0780_valid : cell0780.Valid where
  arc := arc106_valid
  norm := norm0780_valid
  time := time0780_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0781 : CellCertificate := {
  arc := arc107
  norm := norm0781
  time := time0781
  geometry := ⟨1,(69/100),(232541/250000),(21269/25000)⟩
  tangent := ⟨118532,24875,112998⟩
}
theorem cell0781_valid : cell0781.Valid where
  arc := arc107_valid
  norm := norm0781_valid
  time := time0781_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0782 : CellCertificate := {
  arc := arc000
  norm := norm0782
  time := time0782
  geometry := ⟨(41/100),(267777/500000),(29973/31250),(853183/1000000)⟩
  tangent := ⟨104883,18926,122204⟩
}
theorem cell0782_valid : cell0782.Valid where
  arc := arc000_valid
  norm := norm0782_valid
  time := time0782_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0783 : CellCertificate := {
  arc := arc009
  norm := norm0783
  time := time0783
  geometry := ⟨(87/200),(557083/1000000),(478647/500000),(875211/1000000)⟩
  tangent := ⟨117029,24192,113930⟩
}
theorem cell0783_valid : cell0783.Valid where
  arc := arc009_valid
  norm := norm0783_valid
  time := time0783_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0784 : CellCertificate := {
  arc := arc012
  norm := norm0784
  time := time0784
  geometry := ⟨(179/400),(557083/1000000),(478647/500000),(875211/1000000)⟩
  tangent := ⟨117029,24192,113930⟩
}
theorem cell0784_valid : cell0784.Valid where
  arc := arc012_valid
  norm := norm0784_valid
  time := time0784_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0785 : CellCertificate := {
  arc := arc014
  norm := norm0785
  time := time0785
  geometry := ⟨(23/50),(557083/1000000),(478647/500000),(875211/1000000)⟩
  tangent := ⟨117029,24192,113930⟩
}
theorem cell0785_valid : cell0785.Valid where
  arc := arc014_valid
  norm := norm0785_valid
  time := time0785_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0786 : CellCertificate := {
  arc := arc017
  norm := norm0786
  time := time0786
  geometry := ⟨(47/100),(681093/1000000),(960341/1000000),(868373/1000000)⟩
  tangent := ⟨122166,26558,110805⟩
}
theorem cell0786_valid : cell0786.Valid where
  arc := arc017_valid
  norm := norm0786_valid
  time := time0786_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0787 : CellCertificate := {
  arc := arc019
  norm := norm0787
  time := time0787
  geometry := ⟨(12/25),(681093/1000000),(960341/1000000),(868373/1000000)⟩
  tangent := ⟨122166,26558,110805⟩
}
theorem cell0787_valid : cell0787.Valid where
  arc := arc019_valid
  norm := norm0787_valid
  time := time0787_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0788 : CellCertificate := {
  arc := arc021
  norm := norm0788
  time := time0788
  geometry := ⟨(97/200),(681093/1000000),(960341/1000000),(868373/1000000)⟩
  tangent := ⟨122166,26558,110805⟩
}
theorem cell0788_valid : cell0788.Valid where
  arc := arc021_valid
  norm := norm0788_valid
  time := time0788_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0789 : CellCertificate := {
  arc := arc022
  norm := norm0789
  time := time0789
  geometry := ⟨(49/100),(681093/1000000),(960341/1000000),(868373/1000000)⟩
  tangent := ⟨122166,26558,110805⟩
}
theorem cell0789_valid : cell0789.Valid where
  arc := arc022_valid
  norm := norm0789_valid
  time := time0789_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

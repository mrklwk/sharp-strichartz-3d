module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch099
import all Strichartz.RadialEndpoint30NormBatch099
public import Strichartz.RadialAssembly30TimeBatch099
import all Strichartz.RadialAssembly30TimeBatch099

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0990 : CellCertificate := {
  arc := arc106
  norm := norm0990
  time := time0990
  geometry := ⟨(4/5),(851721/1000000),(944313/1000000),(42543/50000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell0990_valid : cell0990.Valid where
  arc := arc106_valid
  norm := norm0990_valid
  time := time0990_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0991 : CellCertificate := {
  arc := arc107
  norm := norm0991
  time := time0991
  geometry := ⟨1,(69/100),(465061/500000),(855567/1000000)⟩
  tangent := ⟨131648,31113,105519⟩
}
theorem cell0991_valid : cell0991.Valid where
  arc := arc107_valid
  norm := norm0991_valid
  time := time0991_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0992 : CellCertificate := {
  arc := arc000
  norm := norm0992
  time := time0992
  geometry := ⟨(41/200),(131839/250000),(963793/1000000),(213257/250000)⟩
  tangent := ⟨114399,23011,115610⟩
}
theorem cell0992_valid : cell0992.Valid where
  arc := arc000_valid
  norm := norm0992_valid
  time := time0992_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0993 : CellCertificate := {
  arc := arc004
  norm := norm0993
  time := time0993
  geometry := ⟨(41/100),(131839/250000),(963793/1000000),(213257/250000)⟩
  tangent := ⟨114399,23011,115610⟩
}
theorem cell0993_valid : cell0993.Valid where
  arc := arc004_valid
  norm := norm0993_valid
  time := time0993_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0994 : CellCertificate := {
  arc := arc009
  norm := norm0994
  time := time0994
  geometry := ⟨(87/200),(5661/10000),(959297/1000000),(875983/1000000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell0994_valid : cell0994.Valid where
  arc := arc009_valid
  norm := norm0994_valid
  time := time0994_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0995 : CellCertificate := {
  arc := arc012
  norm := norm0995
  time := time0995
  geometry := ⟨(179/400),(5661/10000),(959297/1000000),(875983/1000000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell0995_valid : cell0995.Valid where
  arc := arc012_valid
  norm := norm0995_valid
  time := time0995_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0996 : CellCertificate := {
  arc := arc014
  norm := norm0996
  time := time0996
  geometry := ⟨(23/50),(5661/10000),(959297/1000000),(875983/1000000)⟩
  tangent := ⟨127797,29236,107595⟩
}
theorem cell0996_valid : cell0996.Valid where
  arc := arc014_valid
  norm := norm0996_valid
  time := time0996_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0997 : CellCertificate := {
  arc := arc017
  norm := norm0997
  time := time0997
  geometry := ⟨(47/100),(137723/200000),(960659/1000000),(174401/200000)⟩
  tangent := ⟨135610,33079,103476⟩
}
theorem cell0997_valid : cell0997.Valid where
  arc := arc017_valid
  norm := norm0997_valid
  time := time0997_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0998 : CellCertificate := {
  arc := arc019
  norm := norm0998
  time := time0998
  geometry := ⟨(19/40),(137723/200000),(960659/1000000),(174401/200000)⟩
  tangent := ⟨135610,33079,103476⟩
}
theorem cell0998_valid : cell0998.Valid where
  arc := arc019_valid
  norm := norm0998_valid
  time := time0998_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0999 : CellCertificate := {
  arc := arc020
  norm := norm0999
  time := time0999
  geometry := ⟨(12/25),(137723/200000),(960659/1000000),(174401/200000)⟩
  tangent := ⟨135610,33079,103476⟩
}
theorem cell0999_valid : cell0999.Valid where
  arc := arc020_valid
  norm := norm0999_valid
  time := time0999_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

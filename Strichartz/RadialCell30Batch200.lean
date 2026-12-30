module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch200
import all Strichartz.RadialEndpoint30NormBatch200
public import Strichartz.RadialAssembly30TimeBatch200
import all Strichartz.RadialAssembly30TimeBatch200

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2000 : CellCertificate := {
  arc := arc107
  norm := norm2000
  time := time2000
  geometry := ⟨1,(69/100),(464893/500000),(10811/12500)⟩
  tangent := ⟨149773,40355,96848⟩
}
theorem cell2000_valid : cell2000.Valid where
  arc := arc107_valid
  norm := norm2000_valid
  time := time2000_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2001 : CellCertificate := {
  arc := arc000
  norm := norm2001
  time := time2001
  geometry := ⟨(41/200),(270691/500000),(967977/1000000),(216561/250000)⟩
  tangent := ⟨136020,33286,103267⟩
}
theorem cell2001_valid : cell2001.Valid where
  arc := arc000_valid
  norm := norm2001_valid
  time := time2001_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2002 : CellCertificate := {
  arc := arc004
  norm := norm2002
  time := time2002
  geometry := ⟨(123/400),(270691/500000),(967977/1000000),(216561/250000)⟩
  tangent := ⟨136020,33286,103267⟩
}
theorem cell2002_valid : cell2002.Valid where
  arc := arc004_valid
  norm := norm2002_valid
  time := time2002_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2003 : CellCertificate := {
  arc := arc005
  norm := norm2003
  time := time2003
  geometry := ⟨(287/800),(270691/500000),(967977/1000000),(216561/250000)⟩
  tangent := ⟨136020,33286,103267⟩
}
theorem cell2003_valid : cell2003.Valid where
  arc := arc005_valid
  norm := norm2003_valid
  time := time2003_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2004 : CellCertificate := {
  arc := arc006
  norm := norm2004
  time := time2004
  geometry := ⟨(41/100),(270691/500000),(967977/1000000),(216561/250000)⟩
  tangent := ⟨136020,33286,103267⟩
}
theorem cell2004_valid : cell2004.Valid where
  arc := arc006_valid
  norm := norm2004_valid
  time := time2004_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2005 : CellCertificate := {
  arc := arc009
  norm := norm2005
  time := time2005
  geometry := ⟨(169/400),(65743/100000),(482769/500000),(881273/1000000)⟩
  tangent := ⟨146591,38692,98251⟩
}
theorem cell2005_valid : cell2005.Valid where
  arc := arc009_valid
  norm := norm2005_valid
  time := time2005_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2006 : CellCertificate := {
  arc := arc010
  norm := norm2006
  time := time2006
  geometry := ⟨(87/200),(65743/100000),(482769/500000),(881273/1000000)⟩
  tangent := ⟨146591,38692,98251⟩
}
theorem cell2006_valid : cell2006.Valid where
  arc := arc010_valid
  norm := norm2006_valid
  time := time2006_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2007 : CellCertificate := {
  arc := arc012
  norm := norm2007
  time := time2007
  geometry := ⟨(353/800),(65743/100000),(482769/500000),(881273/1000000)⟩
  tangent := ⟨146591,38692,98251⟩
}
theorem cell2007_valid : cell2007.Valid where
  arc := arc012_valid
  norm := norm2007_valid
  time := time2007_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2008 : CellCertificate := {
  arc := arc013
  norm := norm2008
  time := time2008
  geometry := ⟨(179/400),(65743/100000),(482769/500000),(881273/1000000)⟩
  tangent := ⟨146591,38692,98251⟩
}
theorem cell2008_valid : cell2008.Valid where
  arc := arc013_valid
  norm := norm2008_valid
  time := time2008_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2009 : CellCertificate := {
  arc := arc014
  norm := norm2009
  time := time2009
  geometry := ⟨(363/800),(65743/100000),(482769/500000),(881273/1000000)⟩
  tangent := ⟨146591,38692,98251⟩
}
theorem cell2009_valid : cell2009.Valid where
  arc := arc014_valid
  norm := norm2009_valid
  time := time2009_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch000
import all Strichartz.RadialEndpoint30NormBatch000
public import Strichartz.RadialAssembly30TimeBatch000
import all Strichartz.RadialAssembly30TimeBatch000

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0000 : CellCertificate := {
  arc := arc000
  norm := norm0000
  time := time0000
  geometry := ⟨(41/100),(57763/100000),(78271/100000),(12914/15625)⟩
  tangent := ⟨267000,103628,64101⟩
}
theorem cell0000_valid : cell0000.Valid where
  arc := arc000_valid
  norm := norm0000_valid
  time := time0000_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0001 : CellCertificate := {
  arc := arc009
  norm := norm0001
  time := time0001
  geometry := ⟨(23/50),(274109/500000),(907839/1000000),(426553/500000)⟩
  tangent := ⟨94009,14670,130890⟩
}
theorem cell0001_valid : cell0001.Valid where
  arc := arc009_valid
  norm := norm0001_valid
  time := time0001_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0002 : CellCertificate := {
  arc := arc017
  norm := norm0002
  time := time0002
  geometry := ⟨(1/2),(101201/200000),(477157/500000),(26521/31250)⟩
  tangent := ⟨94024,14676,130875⟩
}
theorem cell0002_valid : cell0002.Valid where
  arc := arc017_valid
  norm := norm0002_valid
  time := time0002_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0003 : CellCertificate := {
  arc := arc027
  norm := norm0003
  time := time0003
  geometry := ⟨(11/20),(78257/125000),(193051/200000),(83313/100000)⟩
  tangent := ⟨95501,15226,129614⟩
}
theorem cell0003_valid : cell0003.Valid where
  arc := arc027_valid
  norm := norm0003_valid
  time := time0003_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0004 : CellCertificate := {
  arc := arc069
  norm := norm0004
  time := time0004
  geometry := ⟨(3/5),(43401/62500),(12071/12500),(821567/1000000)⟩
  tangent := ⟨95504,15227,129612⟩
}
theorem cell0004_valid : cell0004.Valid where
  arc := arc069_valid
  norm := norm0004_valid
  time := time0004_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0005 : CellCertificate := {
  arc := arc095
  norm := norm0005
  time := time0005
  geometry := ⟨(17/25),(18511/25000),(962619/1000000),(50879/62500)⟩
  tangent := ⟨95540,15241,129579⟩
}
theorem cell0005_valid : cell0005.Valid where
  arc := arc095_valid
  norm := norm0005_valid
  time := time0005_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0006 : CellCertificate := {
  arc := arc105
  norm := norm0006
  time := time0006
  geometry := ⟨(4/5),(199893/250000),(955419/1000000),(809201/1000000)⟩
  tangent := ⟨95516,15232,129600⟩
}
theorem cell0006_valid : cell0006.Valid where
  arc := arc105_valid
  norm := norm0006_valid
  time := time0006_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0007 : CellCertificate := {
  arc := arc107
  norm := norm0007
  time := time0007
  geometry := ⟨1,(874351/1000000),(235851/250000),(202873/250000)⟩
  tangent := ⟨96133,15466,129076⟩
}
theorem cell0007_valid : cell0007.Valid where
  arc := arc107_valid
  norm := norm0007_valid
  time := time0007_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0008 : CellCertificate := {
  arc := arc000
  norm := norm0008
  time := time0008
  geometry := ⟨(41/100),(57763/100000),(835001/1000000),(828967/1000000)⟩
  tangent := ⟨267000,103628,64101⟩
}
theorem cell0008_valid : cell0008.Valid where
  arc := arc000_valid
  norm := norm0008_valid
  time := time0008_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0009 : CellCertificate := {
  arc := arc009
  norm := norm0009
  time := time0009
  geometry := ⟨(23/50),(548163/1000000),(180563/200000),(853747/1000000)⟩
  tangent := ⟨94040,14682,130861⟩
}
theorem cell0009_valid : cell0009.Valid where
  arc := arc009_valid
  norm := norm0009_valid
  time := time0009_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

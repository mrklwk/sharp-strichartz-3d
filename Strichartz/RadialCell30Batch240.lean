module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch240
import all Strichartz.RadialEndpoint30NormBatch240
public import Strichartz.RadialAssembly30TimeBatch240
import all Strichartz.RadialAssembly30TimeBatch240

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2400 : CellCertificate := {
  arc := arc005
  norm := norm2400
  time := time2400
  geometry := ⟨(287/800),(531393/1000000),(489437/500000),(857769/1000000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell2400_valid : cell2400.Valid where
  arc := arc005_valid
  norm := norm2400_valid
  time := time2400_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2401 : CellCertificate := {
  arc := arc006
  norm := norm2401
  time := time2401
  geometry := ⟨(38437/100000),(531393/1000000),(489437/500000),(857769/1000000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell2401_valid : cell2401.Valid where
  arc := arc006_valid
  norm := norm2401_valid
  time := time2401_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2402 : CellCertificate := {
  arc := arc007
  norm := norm2402
  time := time2402
  geometry := ⟨(19859/50000),(531393/1000000),(489437/500000),(857769/1000000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell2402_valid : cell2402.Valid where
  arc := arc007_valid
  norm := norm2402_valid
  time := time2402_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2403 : CellCertificate := {
  arc := arc008
  norm := norm2403
  time := time2403
  geometry := ⟨(41/100),(531393/1000000),(489437/500000),(857769/1000000)⟩
  tangent := ⟨139713,35149,101454⟩
}
theorem cell2403_valid : cell2403.Valid where
  arc := arc008_valid
  norm := norm2403_valid
  time := time2403_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2404 : CellCertificate := {
  arc := arc009
  norm := norm2404
  time := time2404
  geometry := ⟨(169/400),(647833/1000000),(985417/1000000),(419293/500000)⟩
  tangent := ⟨142891,36777,99943⟩
}
theorem cell2404_valid : cell2404.Valid where
  arc := arc009_valid
  norm := norm2404_valid
  time := time2404_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2405 : CellCertificate := {
  arc := arc010
  norm := norm2405
  time := time2405
  geometry := ⟨(87/200),(647833/1000000),(985417/1000000),(419293/500000)⟩
  tangent := ⟨142891,36777,99943⟩
}
theorem cell2405_valid : cell2405.Valid where
  arc := arc010_valid
  norm := norm2405_valid
  time := time2405_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2406 : CellCertificate := {
  arc := arc012
  norm := norm2406
  time := time2406
  geometry := ⟨(353/800),(647833/1000000),(985417/1000000),(419293/500000)⟩
  tangent := ⟨142891,36777,99943⟩
}
theorem cell2406_valid : cell2406.Valid where
  arc := arc012_valid
  norm := norm2406_valid
  time := time2406_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2407 : CellCertificate := {
  arc := arc013
  norm := norm2407
  time := time2407
  geometry := ⟨(179/400),(647833/1000000),(985417/1000000),(419293/500000)⟩
  tangent := ⟨142891,36777,99943⟩
}
theorem cell2407_valid : cell2407.Valid where
  arc := arc013_valid
  norm := norm2407_valid
  time := time2407_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2408 : CellCertificate := {
  arc := arc014
  norm := norm2408
  time := time2408
  geometry := ⟨(363/800),(647833/1000000),(985417/1000000),(419293/500000)⟩
  tangent := ⟨142891,36777,99943⟩
}
theorem cell2408_valid : cell2408.Valid where
  arc := arc014_valid
  norm := norm2408_valid
  time := time2408_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2409 : CellCertificate := {
  arc := arc015
  norm := norm2409
  time := time2409
  geometry := ⟨(23/50),(647833/1000000),(985417/1000000),(419293/500000)⟩
  tangent := ⟨142891,36777,99943⟩
}
theorem cell2409_valid : cell2409.Valid where
  arc := arc015_valid
  norm := norm2409_valid
  time := time2409_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch133
import all Strichartz.RadialEndpoint30NormBatch133
public import Strichartz.RadialAssembly30TimeBatch133
import all Strichartz.RadialAssembly30TimeBatch133

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1330 : CellCertificate := {
  arc := arc105
  norm := norm1330
  time := time1330
  geometry := ⟨(37/50),(846671/1000000),(468459/500000),(858341/1000000)⟩
  tangent := ⟨129717,30167,106549⟩
}
theorem cell1330_valid : cell1330.Valid where
  arc := arc105_valid
  norm := norm1330_valid
  time := time1330_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1331 : CellCertificate := {
  arc := arc106
  norm := norm1331
  time := time1331
  geometry := ⟨(4/5),(846671/1000000),(468459/500000),(858341/1000000)⟩
  tangent := ⟨129717,30167,106549⟩
}
theorem cell1331_valid : cell1331.Valid where
  arc := arc106_valid
  norm := norm1331_valid
  time := time1331_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1332 : CellCertificate := {
  arc := arc107
  norm := norm1332
  time := time1332
  geometry := ⟨1,(69/100),(231667/250000),(13291/15625)⟩
  tangent := ⟨124019,27430,109725⟩
}
theorem cell1332_valid : cell1332.Valid where
  arc := arc107_valid
  norm := norm1332_valid
  time := time1332_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1333 : CellCertificate := {
  arc := arc000
  norm := norm1333
  time := time1333
  geometry := ⟨(41/200),(546851/1000000),(120317/125000),(21583/25000)⟩
  tangent := ⟨118531,24875,112997⟩
}
theorem cell1333_valid : cell1333.Valid where
  arc := arc000_valid
  norm := norm1333_valid
  time := time1333_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1334 : CellCertificate := {
  arc := arc004
  norm := norm1334
  time := time1334
  geometry := ⟨(123/400),(546851/1000000),(120317/125000),(21583/25000)⟩
  tangent := ⟨118531,24875,112997⟩
}
theorem cell1334_valid : cell1334.Valid where
  arc := arc004_valid
  norm := norm1334_valid
  time := time1334_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1335 : CellCertificate := {
  arc := arc005
  norm := norm1335
  time := time1335
  geometry := ⟨(287/800),(546851/1000000),(120317/125000),(21583/25000)⟩
  tangent := ⟨118531,24875,112997⟩
}
theorem cell1335_valid : cell1335.Valid where
  arc := arc005_valid
  norm := norm1335_valid
  time := time1335_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1336 : CellCertificate := {
  arc := arc006
  norm := norm1336
  time := time1336
  geometry := ⟨(41/100),(546851/1000000),(120317/125000),(21583/25000)⟩
  tangent := ⟨118531,24875,112997⟩
}
theorem cell1336_valid : cell1336.Valid where
  arc := arc006_valid
  norm := norm1336_valid
  time := time1336_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1337 : CellCertificate := {
  arc := arc009
  norm := norm1337
  time := time1337
  geometry := ⟨(87/200),(308397/500000),(960591/1000000),(435299/500000)⟩
  tangent := ⟨124020,27430,109725⟩
}
theorem cell1337_valid : cell1337.Valid where
  arc := arc009_valid
  norm := norm1337_valid
  time := time1337_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1338 : CellCertificate := {
  arc := arc012
  norm := norm1338
  time := time1338
  geometry := ⟨(179/400),(308397/500000),(960591/1000000),(435299/500000)⟩
  tangent := ⟨124020,27430,109725⟩
}
theorem cell1338_valid : cell1338.Valid where
  arc := arc012_valid
  norm := norm1338_valid
  time := time1338_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1339 : CellCertificate := {
  arc := arc014
  norm := norm1339
  time := time1339
  geometry := ⟨(23/50),(308397/500000),(960591/1000000),(435299/500000)⟩
  tangent := ⟨124020,27430,109725⟩
}
theorem cell1339_valid : cell1339.Valid where
  arc := arc014_valid
  norm := norm1339_valid
  time := time1339_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

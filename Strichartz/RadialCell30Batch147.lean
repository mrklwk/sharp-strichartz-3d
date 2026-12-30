module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch147
import all Strichartz.RadialEndpoint30NormBatch147
public import Strichartz.RadialAssembly30TimeBatch147
import all Strichartz.RadialAssembly30TimeBatch147

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1470 : CellCertificate := {
  arc := arc014
  norm := norm1470
  time := time1470
  geometry := ⟨(23/50),(156679/250000),(961307/1000000),(873133/1000000)⟩
  tangent := ⟨129725,30171,106545⟩
}
theorem cell1470_valid : cell1470.Valid where
  arc := arc014_valid
  norm := norm1470_valid
  time := time1470_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1471 : CellCertificate := {
  arc := arc017
  norm := norm1471
  time := time1471
  geometry := ⟨(47/100),(717601/1000000),(479027/500000),(109489/125000)⟩
  tangent := ⟨135557,33053,103502⟩
}
theorem cell1471_valid : cell1471.Valid where
  arc := arc017_valid
  norm := norm1471_valid
  time := time1471_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1472 : CellCertificate := {
  arc := arc019
  norm := norm1472
  time := time1472
  geometry := ⟨(12/25),(717601/1000000),(479027/500000),(109489/125000)⟩
  tangent := ⟨135557,33053,103502⟩
}
theorem cell1472_valid : cell1472.Valid where
  arc := arc019_valid
  norm := norm1472_valid
  time := time1472_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1473 : CellCertificate := {
  arc := arc021
  norm := norm1473
  time := time1473
  geometry := ⟨(49/100),(717601/1000000),(479027/500000),(109489/125000)⟩
  tangent := ⟨135557,33053,103502⟩
}
theorem cell1473_valid : cell1473.Valid where
  arc := arc021_valid
  norm := norm1473_valid
  time := time1473_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1474 : CellCertificate := {
  arc := arc023
  norm := norm1474
  time := time1474
  geometry := ⟨(99/200),(717601/1000000),(479027/500000),(109489/125000)⟩
  tangent := ⟨135557,33053,103502⟩
}
theorem cell1474_valid : cell1474.Valid where
  arc := arc023_valid
  norm := norm1474_valid
  time := time1474_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1475 : CellCertificate := {
  arc := arc025
  norm := norm1475
  time := time1475
  geometry := ⟨(1/2),(717601/1000000),(479027/500000),(109489/125000)⟩
  tangent := ⟨135557,33053,103502⟩
}
theorem cell1475_valid : cell1475.Valid where
  arc := arc025_valid
  norm := norm1475_valid
  time := time1475_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1476 : CellCertificate := {
  arc := arc027
  norm := norm1476
  time := time1476
  geometry := ⟨(81/160),(151539/200000),(95461/100000),(874677/1000000)⟩
  tangent := ⟨137644,34101,102462⟩
}
theorem cell1476_valid : cell1476.Valid where
  arc := arc027_valid
  norm := norm1476_valid
  time := time1476_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1477 : CellCertificate := {
  arc := arc031
  norm := norm1477
  time := time1477
  geometry := ⟨(41/80),(151539/200000),(95461/100000),(874677/1000000)⟩
  tangent := ⟨137644,34101,102462⟩
}
theorem cell1477_valid : cell1477.Valid where
  arc := arc031_valid
  norm := norm1477_valid
  time := time1477_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1478 : CellCertificate := {
  arc := arc035
  norm := norm1478
  time := time1478
  geometry := ⟨(83/160),(151539/200000),(95461/100000),(874677/1000000)⟩
  tangent := ⟨137644,34101,102462⟩
}
theorem cell1478_valid : cell1478.Valid where
  arc := arc035_valid
  norm := norm1478_valid
  time := time1478_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1479 : CellCertificate := {
  arc := arc037
  norm := norm1479
  time := time1479
  geometry := ⟨(21/40),(151539/200000),(95461/100000),(874677/1000000)⟩
  tangent := ⟨137644,34101,102462⟩
}
theorem cell1479_valid : cell1479.Valid where
  arc := arc037_valid
  norm := norm1479_valid
  time := time1479_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch247
import all Strichartz.RadialEndpoint30NormBatch247
public import Strichartz.RadialAssembly30TimeBatch247
import all Strichartz.RadialAssembly30TimeBatch247

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2470 : CellCertificate := {
  arc := arc035
  norm := norm2470
  time := time2470
  geometry := ⟨(21/40),(45197/62500),(984539/1000000),(815941/1000000)⟩
  tangent := ⟨142652,36654,100055⟩
}
theorem cell2470_valid : cell2470.Valid where
  arc := arc035_valid
  norm := norm2470_valid
  time := time2470_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2471 : CellCertificate := {
  arc := arc039
  norm := norm2471
  time := time2471
  geometry := ⟨(43/80),(45197/62500),(984539/1000000),(815941/1000000)⟩
  tangent := ⟨142652,36654,100055⟩
}
theorem cell2471_valid : cell2471.Valid where
  arc := arc039_valid
  norm := norm2471_valid
  time := time2471_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2472 : CellCertificate := {
  arc := arc047
  norm := norm2472
  time := time2472
  geometry := ⟨(11/20),(45197/62500),(984539/1000000),(815941/1000000)⟩
  tangent := ⟨142652,36654,100055⟩
}
theorem cell2472_valid : cell2472.Valid where
  arc := arc047_valid
  norm := norm2472_valid
  time := time2472_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2473 : CellCertificate := {
  arc := arc069
  norm := norm2473
  time := time2473
  geometry := ⟨(23/40),(190629/250000),(980691/1000000),(101437/125000)⟩
  tangent := ⟨143029,36848,99879⟩
}
theorem cell2473_valid : cell2473.Valid where
  arc := arc069_valid
  norm := norm2473_valid
  time := time2473_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2474 : CellCertificate := {
  arc := arc087
  norm := norm2474
  time := time2474
  geometry := ⟨(3/5),(190629/250000),(980691/1000000),(101437/125000)⟩
  tangent := ⟨143029,36848,99879⟩
}
theorem cell2474_valid : cell2474.Valid where
  arc := arc087_valid
  norm := norm2474_valid
  time := time2474_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2475 : CellCertificate := {
  arc := arc095
  norm := norm2475
  time := time2475
  geometry := ⟨(17/25),(409299/500000),(121889/125000),(808291/1000000)⟩
  tangent := ⟨143156,36913,99820⟩
}
theorem cell2475_valid : cell2475.Valid where
  arc := arc095_valid
  norm := norm2475_valid
  time := time2475_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2476 : CellCertificate := {
  arc := arc105
  norm := norm2476
  time := time2476
  geometry := ⟨(4/5),(691137/1000000),(965873/1000000),(161469/200000)⟩
  tangent := ⟨143183,36927,99808⟩
}
theorem cell2476_valid : cell2476.Valid where
  arc := arc105_valid
  norm := norm2476_valid
  time := time2476_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2477 : CellCertificate := {
  arc := arc107
  norm := norm2477
  time := time2477
  geometry := ⟨1,(69/100),(952609/1000000),(815687/1000000)⟩
  tangent := ⟨144288,37497,99297⟩
}
theorem cell2477_valid : cell2477.Valid where
  arc := arc107_valid
  norm := norm2477_valid
  time := time2477_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2478 : CellCertificate := {
  arc := arc000
  norm := norm2478
  time := time2478
  geometry := ⟨(41/400),(1657/3125),(984901/1000000),(422531/500000)⟩
  tangent := ⟨139147,34864,101723⟩
}
theorem cell2478_valid : cell2478.Valid where
  arc := arc000_valid
  norm := norm2478_valid
  time := time2478_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2479 : CellCertificate := {
  arc := arc003
  norm := norm2479
  time := time2479
  geometry := ⟨(41/200),(1657/3125),(984901/1000000),(422531/500000)⟩
  tangent := ⟨139147,34864,101723⟩
}
theorem cell2479_valid : cell2479.Valid where
  arc := arc003_valid
  norm := norm2479_valid
  time := time2479_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch244
import all Strichartz.RadialEndpoint30NormBatch244
public import Strichartz.RadialAssembly30TimeBatch244
import all Strichartz.RadialAssembly30TimeBatch244

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2440 : CellCertificate := {
  arc := arc017
  norm := norm2440
  time := time2440
  geometry := ⟨(47/100),(345557/500000),(985821/1000000),(413101/500000)⟩
  tangent := ⟨143138,36904,99828⟩
}
theorem cell2440_valid : cell2440.Valid where
  arc := arc017_valid
  norm := norm2440_valid
  time := time2440_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2441 : CellCertificate := {
  arc := arc019
  norm := norm2441
  time := time2441
  geometry := ⟨(12/25),(345557/500000),(985821/1000000),(413101/500000)⟩
  tangent := ⟨143138,36904,99828⟩
}
theorem cell2441_valid : cell2441.Valid where
  arc := arc019_valid
  norm := norm2441_valid
  time := time2441_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2442 : CellCertificate := {
  arc := arc021
  norm := norm2442
  time := time2442
  geometry := ⟨(49/100),(345557/500000),(985821/1000000),(413101/500000)⟩
  tangent := ⟨143138,36904,99828⟩
}
theorem cell2442_valid : cell2442.Valid where
  arc := arc021_valid
  norm := norm2442_valid
  time := time2442_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2443 : CellCertificate := {
  arc := arc023
  norm := norm2443
  time := time2443
  geometry := ⟨(1/2),(345557/500000),(985821/1000000),(413101/500000)⟩
  tangent := ⟨143138,36904,99828⟩
}
theorem cell2443_valid : cell2443.Valid where
  arc := arc023_valid
  norm := norm2443_valid
  time := time2443_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2444 : CellCertificate := {
  arc := arc027
  norm := norm2444
  time := time2444
  geometry := ⟨(41/80),(722911/1000000),(98301/100000),(205143/250000)⟩
  tangent := ⟨143350,37013,99730⟩
}
theorem cell2444_valid : cell2444.Valid where
  arc := arc027_valid
  norm := norm2444_valid
  time := time2444_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2445 : CellCertificate := {
  arc := arc035
  norm := norm2445
  time := time2445
  geometry := ⟨(21/40),(722911/1000000),(98301/100000),(205143/250000)⟩
  tangent := ⟨143350,37013,99730⟩
}
theorem cell2445_valid : cell2445.Valid where
  arc := arc035_valid
  norm := norm2445_valid
  time := time2445_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2446 : CellCertificate := {
  arc := arc039
  norm := norm2446
  time := time2446
  geometry := ⟨(43/80),(722911/1000000),(98301/100000),(205143/250000)⟩
  tangent := ⟨143350,37013,99730⟩
}
theorem cell2446_valid : cell2446.Valid where
  arc := arc039_valid
  norm := norm2446_valid
  time := time2446_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2447 : CellCertificate := {
  arc := arc047
  norm := norm2447
  time := time2447
  geometry := ⟨(11/20),(722911/1000000),(98301/100000),(205143/250000)⟩
  tangent := ⟨143350,37013,99730⟩
}
theorem cell2447_valid : cell2447.Valid where
  arc := arc047_valid
  norm := norm2447_valid
  time := time2447_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2448 : CellCertificate := {
  arc := arc069
  norm := norm2448
  time := time2448
  geometry := ⟨(23/40),(759283/1000000),(979209/1000000),(816097/1000000)⟩
  tangent := ⟨143722,37205,99557⟩
}
theorem cell2448_valid : cell2448.Valid where
  arc := arc069_valid
  norm := norm2448_valid
  time := time2448_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2449 : CellCertificate := {
  arc := arc087
  norm := norm2449
  time := time2449
  geometry := ⟨(3/5),(759283/1000000),(979209/1000000),(816097/1000000)⟩
  tangent := ⟨143722,37205,99557⟩
}
theorem cell2449_valid : cell2449.Valid where
  arc := arc087_valid
  norm := norm2449_valid
  time := time2449_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch242
import all Strichartz.RadialEndpoint30NormBatch242
public import Strichartz.RadialAssembly30TimeBatch242
import all Strichartz.RadialAssembly30TimeBatch242

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2420 : CellCertificate := {
  arc := arc039
  norm := norm2420
  time := time2420
  geometry := ⟨(43/80),(90427/125000),(122683/125000),(412533/500000)⟩
  tangent := ⟨144063,37381,99400⟩
}
theorem cell2420_valid : cell2420.Valid where
  arc := arc039_valid
  norm := norm2420_valid
  time := time2420_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2421 : CellCertificate := {
  arc := arc047
  norm := norm2421
  time := time2421
  geometry := ⟨(11/20),(90427/125000),(122683/125000),(412533/500000)⟩
  tangent := ⟨144063,37381,99400⟩
}
theorem cell2421_valid : cell2421.Valid where
  arc := arc047_valid
  norm := norm2421_valid
  time := time2421_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2422 : CellCertificate := {
  arc := arc069
  norm := norm2422
  time := time2422
  geometry := ⟨(23/40),(378773/500000),(195547/200000),(820511/1000000)⟩
  tangent := ⟨144289,37498,99296⟩
}
theorem cell2422_valid : cell2422.Valid where
  arc := arc069_valid
  norm := norm2422_valid
  time := time2422_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2423 : CellCertificate := {
  arc := arc087
  norm := norm2423
  time := time2423
  geometry := ⟨(3/5),(378773/500000),(195547/200000),(820511/1000000)⟩
  tangent := ⟨144289,37498,99296⟩
}
theorem cell2423_valid : cell2423.Valid where
  arc := arc087_valid
  norm := norm2423_valid
  time := time2423_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2424 : CellCertificate := {
  arc := arc095
  norm := norm2424
  time := time2424
  geometry := ⟨(17/25),(80747/100000),(243053/250000),(163451/200000)⟩
  tangent := ⟨144364,37537,99261⟩
}
theorem cell2424_valid : cell2424.Valid where
  arc := arc095_valid
  norm := norm2424_valid
  time := time2424_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2425 : CellCertificate := {
  arc := arc105
  norm := norm2425
  time := time2425
  geometry := ⟨(4/5),(442979/500000),(6017/6250),(204291/250000)⟩
  tangent := ⟨144853,37789,99039⟩
}
theorem cell2425_valid : cell2425.Valid where
  arc := arc105_valid
  norm := norm2425_valid
  time := time2425_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2426 : CellCertificate := {
  arc := arc107
  norm := norm2426
  time := time2426
  geometry := ⟨1,(69/100),(949361/1000000),(823877/1000000)⟩
  tangent := ⟨145423,38085,98778⟩
}
theorem cell2426_valid : cell2426.Valid where
  arc := arc107_valid
  norm := norm2426_valid
  time := time2426_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2427 : CellCertificate := {
  arc := arc000
  norm := norm2427
  time := time2427
  geometry := ⟨(41/400),(265281/500000),(196273/200000),(213143/250000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell2427_valid : cell2427.Valid where
  arc := arc000_valid
  norm := norm2427_valid
  time := time2427_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2428 : CellCertificate := {
  arc := arc003
  norm := norm2428
  time := time2428
  geometry := ⟨(41/200),(265281/500000),(196273/200000),(213143/250000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell2428_valid : cell2428.Valid where
  arc := arc003_valid
  norm := norm2428_valid
  time := time2428_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2429 : CellCertificate := {
  arc := arc004
  norm := norm2429
  time := time2429
  geometry := ⟨(123/400),(265281/500000),(196273/200000),(213143/250000)⟩
  tangent := ⟨139712,35149,101453⟩
}
theorem cell2429_valid : cell2429.Valid where
  arc := arc004_valid
  norm := norm2429_valid
  time := time2429_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

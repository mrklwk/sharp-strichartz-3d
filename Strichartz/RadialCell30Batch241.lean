module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch241
import all Strichartz.RadialEndpoint30NormBatch241
public import Strichartz.RadialAssembly30TimeBatch241
import all Strichartz.RadialAssembly30TimeBatch241

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2410 : CellCertificate := {
  arc := arc017
  norm := norm2410
  time := time2410
  geometry := ⟨(93/200),(692883/1000000),(984217/1000000),(830587/1000000)⟩
  tangent := ⟨143764,37227,99538⟩
}
theorem cell2410_valid : cell2410.Valid where
  arc := arc017_valid
  norm := norm2410_valid
  time := time2410_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2411 : CellCertificate := {
  arc := arc018
  norm := norm2411
  time := time2411
  geometry := ⟨(47/100),(692883/1000000),(984217/1000000),(830587/1000000)⟩
  tangent := ⟨143764,37227,99538⟩
}
theorem cell2411_valid : cell2411.Valid where
  arc := arc018_valid
  norm := norm2411_valid
  time := time2411_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2412 : CellCertificate := {
  arc := arc019
  norm := norm2412
  time := time2412
  geometry := ⟨(19/40),(692883/1000000),(984217/1000000),(830587/1000000)⟩
  tangent := ⟨143764,37227,99538⟩
}
theorem cell2412_valid : cell2412.Valid where
  arc := arc019_valid
  norm := norm2412_valid
  time := time2412_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2413 : CellCertificate := {
  arc := arc020
  norm := norm2413
  time := time2413
  geometry := ⟨(12/25),(692883/1000000),(984217/1000000),(830587/1000000)⟩
  tangent := ⟨143764,37227,99538⟩
}
theorem cell2413_valid : cell2413.Valid where
  arc := arc020_valid
  norm := norm2413_valid
  time := time2413_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2414 : CellCertificate := {
  arc := arc021
  norm := norm2414
  time := time2414
  geometry := ⟨(97/200),(692883/1000000),(984217/1000000),(830587/1000000)⟩
  tangent := ⟨143764,37227,99538⟩
}
theorem cell2414_valid : cell2414.Valid where
  arc := arc021_valid
  norm := norm2414_valid
  time := time2414_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2415 : CellCertificate := {
  arc := arc022
  norm := norm2415
  time := time2415
  geometry := ⟨(49/100),(692883/1000000),(984217/1000000),(830587/1000000)⟩
  tangent := ⟨143764,37227,99538⟩
}
theorem cell2415_valid : cell2415.Valid where
  arc := arc022_valid
  norm := norm2415_valid
  time := time2415_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2416 : CellCertificate := {
  arc := arc023
  norm := norm2416
  time := time2416
  geometry := ⟨(99/200),(692883/1000000),(984217/1000000),(830587/1000000)⟩
  tangent := ⟨143764,37227,99538⟩
}
theorem cell2416_valid : cell2416.Valid where
  arc := arc023_valid
  norm := norm2416_valid
  time := time2416_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2417 : CellCertificate := {
  arc := arc025
  norm := norm2417
  time := time2417
  geometry := ⟨(1/2),(692883/1000000),(984217/1000000),(830587/1000000)⟩
  tangent := ⟨143764,37227,99538⟩
}
theorem cell2417_valid : cell2417.Valid where
  arc := arc025_valid
  norm := norm2417_valid
  time := time2417_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2418 : CellCertificate := {
  arc := arc027
  norm := norm2418
  time := time2418
  geometry := ⟨(41/80),(90427/125000),(122683/125000),(412533/500000)⟩
  tangent := ⟨144063,37381,99400⟩
}
theorem cell2418_valid : cell2418.Valid where
  arc := arc027_valid
  norm := norm2418_valid
  time := time2418_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2419 : CellCertificate := {
  arc := arc035
  norm := norm2419
  time := time2419
  geometry := ⟨(21/40),(90427/125000),(122683/125000),(412533/500000)⟩
  tangent := ⟨144063,37381,99400⟩
}
theorem cell2419_valid : cell2419.Valid where
  arc := arc035_valid
  norm := norm2419_valid
  time := time2419_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

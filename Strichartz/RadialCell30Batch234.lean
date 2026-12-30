module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch234
import all Strichartz.RadialEndpoint30NormBatch234
public import Strichartz.RadialAssembly30TimeBatch234
import all Strichartz.RadialAssembly30TimeBatch234

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2340 : CellCertificate := {
  arc := arc015
  norm := norm2340
  time := time2340
  geometry := ⟨(45687/100000),(81321/125000),(3068/3125),(13244/15625)⟩
  tangent := ⟨143724,37206,99557⟩
}
theorem cell2340_valid : cell2340.Valid where
  arc := arc015_valid
  norm := norm2340_valid
  time := time2340_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2341 : CellCertificate := {
  arc := arc016
  norm := norm2341
  time := time2341
  geometry := ⟨(23/50),(81321/125000),(3068/3125),(13244/15625)⟩
  tangent := ⟨143724,37206,99557⟩
}
theorem cell2341_valid : cell2341.Valid where
  arc := arc016_valid
  norm := norm2341_valid
  time := time2341_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2342 : CellCertificate := {
  arc := arc017
  norm := norm2342
  time := time2342
  geometry := ⟨(93/200),(348837/500000),(15326/15625),(838981/1000000)⟩
  tangent := ⟨144792,37758,99066⟩
}
theorem cell2342_valid : cell2342.Valid where
  arc := arc017_valid
  norm := norm2342_valid
  time := time2342_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2343 : CellCertificate := {
  arc := arc018
  norm := norm2343
  time := time2343
  geometry := ⟨(47/100),(348837/500000),(15326/15625),(838981/1000000)⟩
  tangent := ⟨144792,37758,99066⟩
}
theorem cell2343_valid : cell2343.Valid where
  arc := arc018_valid
  norm := norm2343_valid
  time := time2343_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2344 : CellCertificate := {
  arc := arc019
  norm := norm2344
  time := time2344
  geometry := ⟨(19/40),(348837/500000),(15326/15625),(838981/1000000)⟩
  tangent := ⟨144792,37758,99066⟩
}
theorem cell2344_valid : cell2344.Valid where
  arc := arc019_valid
  norm := norm2344_valid
  time := time2344_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2345 : CellCertificate := {
  arc := arc020
  norm := norm2345
  time := time2345
  geometry := ⟨(12/25),(348837/500000),(15326/15625),(838981/1000000)⟩
  tangent := ⟨144792,37758,99066⟩
}
theorem cell2345_valid : cell2345.Valid where
  arc := arc020_valid
  norm := norm2345_valid
  time := time2345_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2346 : CellCertificate := {
  arc := arc021
  norm := norm2346
  time := time2346
  geometry := ⟨(97/200),(348837/500000),(15326/15625),(838981/1000000)⟩
  tangent := ⟨144792,37758,99066⟩
}
theorem cell2346_valid : cell2346.Valid where
  arc := arc021_valid
  norm := norm2346_valid
  time := time2346_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2347 : CellCertificate := {
  arc := arc022
  norm := norm2347
  time := time2347
  geometry := ⟨(49/100),(348837/500000),(15326/15625),(838981/1000000)⟩
  tangent := ⟨144792,37758,99066⟩
}
theorem cell2347_valid : cell2347.Valid where
  arc := arc022_valid
  norm := norm2347_valid
  time := time2347_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2348 : CellCertificate := {
  arc := arc023
  norm := norm2348
  time := time2348
  geometry := ⟨(99/200),(348837/500000),(15326/15625),(838981/1000000)⟩
  tangent := ⟨144792,37758,99066⟩
}
theorem cell2348_valid : cell2348.Valid where
  arc := arc023_valid
  norm := norm2348_valid
  time := time2348_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2349 : CellCertificate := {
  arc := arc025
  norm := norm2349
  time := time2349
  geometry := ⟨(1/2),(348837/500000),(15326/15625),(838981/1000000)⟩
  tangent := ⟨144792,37758,99066⟩
}
theorem cell2349_valid : cell2349.Valid where
  arc := arc025_valid
  norm := norm2349_valid
  time := time2349_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

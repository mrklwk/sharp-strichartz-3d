module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch230
import all Strichartz.RadialEndpoint30NormBatch230
public import Strichartz.RadialAssembly30TimeBatch230
import all Strichartz.RadialAssembly30TimeBatch230

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2300 : CellCertificate := {
  arc := arc012
  norm := norm2300
  time := time2300
  geometry := ⟨(353/800),(325953/500000),(979859/1000000),(13312/15625)⟩
  tangent := ⟨144289,37498,99296⟩
}
theorem cell2300_valid : cell2300.Valid where
  arc := arc012_valid
  norm := norm2300_valid
  time := time2300_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2301 : CellCertificate := {
  arc := arc013
  norm := norm2301
  time := time2301
  geometry := ⟨(179/400),(325953/500000),(979859/1000000),(13312/15625)⟩
  tangent := ⟨144289,37498,99296⟩
}
theorem cell2301_valid : cell2301.Valid where
  arc := arc013_valid
  norm := norm2301_valid
  time := time2301_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2302 : CellCertificate := {
  arc := arc014
  norm := norm2302
  time := time2302
  geometry := ⟨(363/800),(325953/500000),(979859/1000000),(13312/15625)⟩
  tangent := ⟨144289,37498,99296⟩
}
theorem cell2302_valid : cell2302.Valid where
  arc := arc014_valid
  norm := norm2302_valid
  time := time2302_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2303 : CellCertificate := {
  arc := arc015
  norm := norm2303
  time := time2303
  geometry := ⟨(45687/100000),(325953/500000),(979859/1000000),(13312/15625)⟩
  tangent := ⟨144289,37498,99296⟩
}
theorem cell2303_valid : cell2303.Valid where
  arc := arc015_valid
  norm := norm2303_valid
  time := time2303_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2304 : CellCertificate := {
  arc := arc016
  norm := norm2304
  time := time2304
  geometry := ⟨(23/50),(325953/500000),(979859/1000000),(13312/15625)⟩
  tangent := ⟨144289,37498,99296⟩
}
theorem cell2304_valid : cell2304.Valid where
  arc := arc016_valid
  norm := norm2304_valid
  time := time2304_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2305 : CellCertificate := {
  arc := arc017
  norm := norm2305
  time := time2305
  geometry := ⟨(93/200),(349879/500000),(979233/1000000),(168717/200000)⟩
  tangent := ⟨145418,38082,98781⟩
}
theorem cell2305_valid : cell2305.Valid where
  arc := arc017_valid
  norm := norm2305_valid
  time := time2305_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2306 : CellCertificate := {
  arc := arc018
  norm := norm2306
  time := time2306
  geometry := ⟨(47/100),(349879/500000),(979233/1000000),(168717/200000)⟩
  tangent := ⟨145418,38082,98781⟩
}
theorem cell2306_valid : cell2306.Valid where
  arc := arc018_valid
  norm := norm2306_valid
  time := time2306_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2307 : CellCertificate := {
  arc := arc019
  norm := norm2307
  time := time2307
  geometry := ⟨(19/40),(349879/500000),(979233/1000000),(168717/200000)⟩
  tangent := ⟨145418,38082,98781⟩
}
theorem cell2307_valid : cell2307.Valid where
  arc := arc019_valid
  norm := norm2307_valid
  time := time2307_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2308 : CellCertificate := {
  arc := arc020
  norm := norm2308
  time := time2308
  geometry := ⟨(12/25),(349879/500000),(979233/1000000),(168717/200000)⟩
  tangent := ⟨145418,38082,98781⟩
}
theorem cell2308_valid : cell2308.Valid where
  arc := arc020_valid
  norm := norm2308_valid
  time := time2308_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2309 : CellCertificate := {
  arc := arc021
  norm := norm2309
  time := time2309
  geometry := ⟨(97/200),(349879/500000),(979233/1000000),(168717/200000)⟩
  tangent := ⟨145418,38082,98781⟩
}
theorem cell2309_valid : cell2309.Valid where
  arc := arc021_valid
  norm := norm2309_valid
  time := time2309_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch229
import all Strichartz.RadialEndpoint30NormBatch229
public import Strichartz.RadialAssembly30TimeBatch229
import all Strichartz.RadialAssembly30TimeBatch229

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2290 : CellCertificate := {
  arc := arc107
  norm := norm2290
  time := time2290
  geometry := ⟨1,(69/100),(18849/20000),(419901/500000)⟩
  tangent := ⟨147684,39261,97765⟩
}
theorem cell2290_valid : cell2290.Valid where
  arc := arc107_valid
  norm := norm2290_valid
  time := time2290_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2291 : CellCertificate := {
  arc := arc000
  norm := norm2291
  time := time2291
  geometry := ⟨(41/200),(108387/200000),(970727/1000000),(2722/3125)⟩
  tangent := ⟨141167,35893,100754⟩
}
theorem cell2291_valid : cell2291.Valid where
  arc := arc000_valid
  norm := norm2291_valid
  time := time2291_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2292 : CellCertificate := {
  arc := arc004
  norm := norm2292
  time := time2292
  geometry := ⟨(123/400),(108387/200000),(970727/1000000),(2722/3125)⟩
  tangent := ⟨141167,35893,100754⟩
}
theorem cell2292_valid : cell2292.Valid where
  arc := arc004_valid
  norm := norm2292_valid
  time := time2292_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2293 : CellCertificate := {
  arc := arc005
  norm := norm2293
  time := time2293
  geometry := ⟨(287/800),(108387/200000),(970727/1000000),(2722/3125)⟩
  tangent := ⟨141167,35893,100754⟩
}
theorem cell2293_valid : cell2293.Valid where
  arc := arc005_valid
  norm := norm2293_valid
  time := time2293_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2294 : CellCertificate := {
  arc := arc006
  norm := norm2294
  time := time2294
  geometry := ⟨(38437/100000),(108387/200000),(970727/1000000),(2722/3125)⟩
  tangent := ⟨141167,35893,100754⟩
}
theorem cell2294_valid : cell2294.Valid where
  arc := arc006_valid
  norm := norm2294_valid
  time := time2294_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2295 : CellCertificate := {
  arc := arc007
  norm := norm2295
  time := time2295
  geometry := ⟨(19859/50000),(108387/200000),(970727/1000000),(2722/3125)⟩
  tangent := ⟨141167,35893,100754⟩
}
theorem cell2295_valid : cell2295.Valid where
  arc := arc007_valid
  norm := norm2295_valid
  time := time2295_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2296 : CellCertificate := {
  arc := arc008
  norm := norm2296
  time := time2296
  geometry := ⟨(41/100),(108387/200000),(970727/1000000),(2722/3125)⟩
  tangent := ⟨141167,35893,100754⟩
}
theorem cell2296_valid : cell2296.Valid where
  arc := arc008_valid
  norm := norm2296_valid
  time := time2296_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2297 : CellCertificate := {
  arc := arc009
  norm := norm2297
  time := time2297
  geometry := ⟨(169/400),(325953/500000),(979859/1000000),(13312/15625)⟩
  tangent := ⟨144289,37498,99296⟩
}
theorem cell2297_valid : cell2297.Valid where
  arc := arc009_valid
  norm := norm2297_valid
  time := time2297_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2298 : CellCertificate := {
  arc := arc010
  norm := norm2298
  time := time2298
  geometry := ⟨(343/800),(325953/500000),(979859/1000000),(13312/15625)⟩
  tangent := ⟨144289,37498,99296⟩
}
theorem cell2298_valid : cell2298.Valid where
  arc := arc010_valid
  norm := norm2298_valid
  time := time2298_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2299 : CellCertificate := {
  arc := arc011
  norm := norm2299
  time := time2299
  geometry := ⟨(87/200),(325953/500000),(979859/1000000),(13312/15625)⟩
  tangent := ⟨144289,37498,99296⟩
}
theorem cell2299_valid : cell2299.Valid where
  arc := arc011_valid
  norm := norm2299_valid
  time := time2299_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch226
import all Strichartz.RadialEndpoint30NormBatch226
public import Strichartz.RadialAssembly30TimeBatch226
import all Strichartz.RadialAssembly30TimeBatch226

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2260 : CellCertificate := {
  arc := arc010
  norm := norm2260
  time := time2260
  geometry := ⟨(343/800),(326529/500000),(488967/500000),(856343/1000000)⟩
  tangent := ⟨144857,37791,99037⟩
}
theorem cell2260_valid : cell2260.Valid where
  arc := arc010_valid
  norm := norm2260_valid
  time := time2260_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2261 : CellCertificate := {
  arc := arc011
  norm := norm2261
  time := time2261
  geometry := ⟨(87/200),(326529/500000),(488967/500000),(856343/1000000)⟩
  tangent := ⟨144857,37791,99037⟩
}
theorem cell2261_valid : cell2261.Valid where
  arc := arc011_valid
  norm := norm2261_valid
  time := time2261_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2262 : CellCertificate := {
  arc := arc012
  norm := norm2262
  time := time2262
  geometry := ⟨(353/800),(326529/500000),(488967/500000),(856343/1000000)⟩
  tangent := ⟨144857,37791,99037⟩
}
theorem cell2262_valid : cell2262.Valid where
  arc := arc012_valid
  norm := norm2262_valid
  time := time2262_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2263 : CellCertificate := {
  arc := arc013
  norm := norm2263
  time := time2263
  geometry := ⟨(179/400),(326529/500000),(488967/500000),(856343/1000000)⟩
  tangent := ⟨144857,37791,99037⟩
}
theorem cell2263_valid : cell2263.Valid where
  arc := arc013_valid
  norm := norm2263_valid
  time := time2263_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2264 : CellCertificate := {
  arc := arc014
  norm := norm2264
  time := time2264
  geometry := ⟨(363/800),(326529/500000),(488967/500000),(856343/1000000)⟩
  tangent := ⟨144857,37791,99037⟩
}
theorem cell2264_valid : cell2264.Valid where
  arc := arc014_valid
  norm := norm2264_valid
  time := time2264_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2265 : CellCertificate := {
  arc := arc015
  norm := norm2265
  time := time2265
  geometry := ⟨(45687/100000),(326529/500000),(488967/500000),(856343/1000000)⟩
  tangent := ⟨144857,37791,99037⟩
}
theorem cell2265_valid : cell2265.Valid where
  arc := arc015_valid
  norm := norm2265_valid
  time := time2265_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2266 : CellCertificate := {
  arc := arc016
  norm := norm2266
  time := time2266
  geometry := ⟨(23/50),(326529/500000),(488967/500000),(856343/1000000)⟩
  tangent := ⟨144857,37791,99037⟩
}
theorem cell2266_valid : cell2266.Valid where
  arc := arc016_valid
  norm := norm2266_valid
  time := time2266_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2267 : CellCertificate := {
  arc := arc017
  norm := norm2267
  time := time2267
  geometry := ⟨(93/200),(351251/500000),(977539/1000000),(847703/1000000)⟩
  tangent := ⟨145772,38266,98620⟩
}
theorem cell2267_valid : cell2267.Valid where
  arc := arc017_valid
  norm := norm2267_valid
  time := time2267_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2268 : CellCertificate := {
  arc := arc018
  norm := norm2268
  time := time2268
  geometry := ⟨(47/100),(351251/500000),(977539/1000000),(847703/1000000)⟩
  tangent := ⟨145772,38266,98620⟩
}
theorem cell2268_valid : cell2268.Valid where
  arc := arc018_valid
  norm := norm2268_valid
  time := time2268_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2269 : CellCertificate := {
  arc := arc019
  norm := norm2269
  time := time2269
  geometry := ⟨(19/40),(351251/500000),(977539/1000000),(847703/1000000)⟩
  tangent := ⟨145772,38266,98620⟩
}
theorem cell2269_valid : cell2269.Valid where
  arc := arc019_valid
  norm := norm2269_valid
  time := time2269_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch225
import all Strichartz.RadialEndpoint30NormBatch225
public import Strichartz.RadialAssembly30TimeBatch225
import all Strichartz.RadialAssembly30TimeBatch225

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2250 : CellCertificate := {
  arc := arc102
  norm := norm2250
  time := time2250
  geometry := ⟨(17/25),(798119/1000000),(30137/31250),(419127/500000)⟩
  tangent := ⟨147231,39025,97966⟩
}
theorem cell2250_valid : cell2250.Valid where
  arc := arc102_valid
  norm := norm2250_valid
  time := time2250_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2251 : CellCertificate := {
  arc := arc105
  norm := norm2251
  time := time2251
  geometry := ⟨(4/5),(864407/1000000),(95481/100000),(837639/1000000)⟩
  tangent := ⟨147463,39146,97862⟩
}
theorem cell2251_valid : cell2251.Valid where
  arc := arc105_valid
  norm := norm2251_valid
  time := time2251_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2252 : CellCertificate := {
  arc := arc107
  norm := norm2252
  time := time2252
  geometry := ⟨1,(69/100),(470343/500000),(168733/200000)⟩
  tangent := ⟨148087,39472,97586⟩
}
theorem cell2252_valid : cell2252.Valid where
  arc := arc107_valid
  norm := norm2252_valid
  time := time2252_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2253 : CellCertificate := {
  arc := arc000
  norm := norm2253
  time := time2253
  geometry := ⟨(41/200),(548777/1000000),(120963/125000),(875129/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell2253_valid : cell2253.Valid where
  arc := arc000_valid
  norm := norm2253_valid
  time := time2253_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2254 : CellCertificate := {
  arc := arc004
  norm := norm2254
  time := time2254
  geometry := ⟨(123/400),(548777/1000000),(120963/125000),(875129/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell2254_valid : cell2254.Valid where
  arc := arc004_valid
  norm := norm2254_valid
  time := time2254_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2255 : CellCertificate := {
  arc := arc005
  norm := norm2255
  time := time2255
  geometry := ⟨(287/800),(548777/1000000),(120963/125000),(875129/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell2255_valid : cell2255.Valid where
  arc := arc005_valid
  norm := norm2255_valid
  time := time2255_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2256 : CellCertificate := {
  arc := arc006
  norm := norm2256
  time := time2256
  geometry := ⟨(38437/100000),(548777/1000000),(120963/125000),(875129/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell2256_valid : cell2256.Valid where
  arc := arc006_valid
  norm := norm2256_valid
  time := time2256_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2257 : CellCertificate := {
  arc := arc007
  norm := norm2257
  time := time2257
  geometry := ⟨(19859/50000),(548777/1000000),(120963/125000),(875129/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell2257_valid : cell2257.Valid where
  arc := arc007_valid
  norm := norm2257_valid
  time := time2257_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2258 : CellCertificate := {
  arc := arc008
  norm := norm2258
  time := time2258
  geometry := ⟨(41/100),(548777/1000000),(120963/125000),(875129/1000000)⟩
  tangent := ⟨141787,36208,100464⟩
}
theorem cell2258_valid : cell2258.Valid where
  arc := arc008_valid
  norm := norm2258_valid
  time := time2258_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2259 : CellCertificate := {
  arc := arc009
  norm := norm2259
  time := time2259
  geometry := ⟨(169/400),(326529/500000),(488967/500000),(856343/1000000)⟩
  tangent := ⟨144857,37791,99037⟩
}
theorem cell2259_valid : cell2259.Valid where
  arc := arc009_valid
  norm := norm2259_valid
  time := time2259_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

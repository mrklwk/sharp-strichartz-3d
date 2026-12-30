module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch233
import all Strichartz.RadialEndpoint30NormBatch233
public import Strichartz.RadialAssembly30TimeBatch233
import all Strichartz.RadialAssembly30TimeBatch233

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2330 : CellCertificate := {
  arc := arc005
  norm := norm2330
  time := time2330
  geometry := ⟨(287/800),(268377/500000),(194709/200000),(866771/1000000)⟩
  tangent := ⟨140440,35522,101100⟩
}
theorem cell2330_valid : cell2330.Valid where
  arc := arc005_valid
  norm := norm2330_valid
  time := time2330_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2331 : CellCertificate := {
  arc := arc006
  norm := norm2331
  time := time2331
  geometry := ⟨(38437/100000),(268377/500000),(194709/200000),(866771/1000000)⟩
  tangent := ⟨140440,35522,101100⟩
}
theorem cell2331_valid : cell2331.Valid where
  arc := arc006_valid
  norm := norm2331_valid
  time := time2331_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2332 : CellCertificate := {
  arc := arc007
  norm := norm2332
  time := time2332
  geometry := ⟨(19859/50000),(268377/500000),(194709/200000),(866771/1000000)⟩
  tangent := ⟨140440,35522,101100⟩
}
theorem cell2332_valid : cell2332.Valid where
  arc := arc007_valid
  norm := norm2332_valid
  time := time2332_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2333 : CellCertificate := {
  arc := arc008
  norm := norm2333
  time := time2333
  geometry := ⟨(41/100),(268377/500000),(194709/200000),(866771/1000000)⟩
  tangent := ⟨140440,35522,101100⟩
}
theorem cell2333_valid : cell2333.Valid where
  arc := arc008_valid
  norm := norm2333_valid
  time := time2333_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2334 : CellCertificate := {
  arc := arc009
  norm := norm2334
  time := time2334
  geometry := ⟨(169/400),(81321/125000),(3068/3125),(13244/15625)⟩
  tangent := ⟨143724,37206,99557⟩
}
theorem cell2334_valid : cell2334.Valid where
  arc := arc009_valid
  norm := norm2334_valid
  time := time2334_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2335 : CellCertificate := {
  arc := arc010
  norm := norm2335
  time := time2335
  geometry := ⟨(343/800),(81321/125000),(3068/3125),(13244/15625)⟩
  tangent := ⟨143724,37206,99557⟩
}
theorem cell2335_valid : cell2335.Valid where
  arc := arc010_valid
  norm := norm2335_valid
  time := time2335_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2336 : CellCertificate := {
  arc := arc011
  norm := norm2336
  time := time2336
  geometry := ⟨(87/200),(81321/125000),(3068/3125),(13244/15625)⟩
  tangent := ⟨143724,37206,99557⟩
}
theorem cell2336_valid : cell2336.Valid where
  arc := arc011_valid
  norm := norm2336_valid
  time := time2336_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2337 : CellCertificate := {
  arc := arc012
  norm := norm2337
  time := time2337
  geometry := ⟨(353/800),(81321/125000),(3068/3125),(13244/15625)⟩
  tangent := ⟨143724,37206,99557⟩
}
theorem cell2337_valid : cell2337.Valid where
  arc := arc012_valid
  norm := norm2337_valid
  time := time2337_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2338 : CellCertificate := {
  arc := arc013
  norm := norm2338
  time := time2338
  geometry := ⟨(179/400),(81321/125000),(3068/3125),(13244/15625)⟩
  tangent := ⟨143724,37206,99557⟩
}
theorem cell2338_valid : cell2338.Valid where
  arc := arc013_valid
  norm := norm2338_valid
  time := time2338_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2339 : CellCertificate := {
  arc := arc014
  norm := norm2339
  time := time2339
  geometry := ⟨(363/800),(81321/125000),(3068/3125),(13244/15625)⟩
  tangent := ⟨143724,37206,99557⟩
}
theorem cell2339_valid : cell2339.Valid where
  arc := arc014_valid
  norm := norm2339_valid
  time := time2339_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

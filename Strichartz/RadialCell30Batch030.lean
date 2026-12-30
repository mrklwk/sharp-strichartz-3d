module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch030
import all Strichartz.RadialEndpoint30NormBatch030
public import Strichartz.RadialAssembly30TimeBatch030
import all Strichartz.RadialAssembly30TimeBatch030

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0300 : CellCertificate := {
  arc := arc019
  norm := norm0300
  time := time0300
  geometry := ⟨(12/25),(330829/500000),(959653/1000000),(215411/250000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0300_valid : cell0300.Valid where
  arc := arc019_valid
  norm := norm0300_valid
  time := time0300_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0301 : CellCertificate := {
  arc := arc021
  norm := norm0301
  time := time0301
  geometry := ⟨(49/100),(330829/500000),(959653/1000000),(215411/250000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0301_valid : cell0301.Valid where
  arc := arc021_valid
  norm := norm0301_valid
  time := time0301_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0302 : CellCertificate := {
  arc := arc023
  norm := norm0302
  time := time0302
  geometry := ⟨(99/200),(330829/500000),(959653/1000000),(215411/250000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0302_valid : cell0302.Valid where
  arc := arc023_valid
  norm := norm0302_valid
  time := time0302_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0303 : CellCertificate := {
  arc := arc025
  norm := norm0303
  time := time0303
  geometry := ⟨(1/2),(330829/500000),(959653/1000000),(215411/250000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0303_valid : cell0303.Valid where
  arc := arc025_valid
  norm := norm0303_valid
  time := time0303_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0304 : CellCertificate := {
  arc := arc027
  norm := norm0304
  time := time0304
  geometry := ⟨(81/160),(365117/500000),(960249/1000000),(106453/125000)⟩
  tangent := ⟨103254,18259,123420⟩
}
theorem cell0304_valid : cell0304.Valid where
  arc := arc027_valid
  norm := norm0304_valid
  time := time0304_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0305 : CellCertificate := {
  arc := arc031
  norm := norm0305
  time := time0305
  geometry := ⟨(41/80),(365117/500000),(960249/1000000),(106453/125000)⟩
  tangent := ⟨103254,18259,123420⟩
}
theorem cell0305_valid : cell0305.Valid where
  arc := arc031_valid
  norm := norm0305_valid
  time := time0305_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0306 : CellCertificate := {
  arc := arc035
  norm := norm0306
  time := time0306
  geometry := ⟨(83/160),(365117/500000),(960249/1000000),(106453/125000)⟩
  tangent := ⟨103254,18259,123420⟩
}
theorem cell0306_valid : cell0306.Valid where
  arc := arc035_valid
  norm := norm0306_valid
  time := time0306_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0307 : CellCertificate := {
  arc := arc037
  norm := norm0307
  time := time0307
  geometry := ⟨(21/40),(365117/500000),(960249/1000000),(106453/125000)⟩
  tangent := ⟨103254,18259,123420⟩
}
theorem cell0307_valid : cell0307.Valid where
  arc := arc037_valid
  norm := norm0307_valid
  time := time0307_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0308 : CellCertificate := {
  arc := arc039
  norm := norm0308
  time := time0308
  geometry := ⟨(17/32),(365117/500000),(960249/1000000),(106453/125000)⟩
  tangent := ⟨103254,18259,123420⟩
}
theorem cell0308_valid : cell0308.Valid where
  arc := arc039_valid
  norm := norm0308_valid
  time := time0308_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0309 : CellCertificate := {
  arc := arc043
  norm := norm0309
  time := time0309
  geometry := ⟨(43/80),(365117/500000),(960249/1000000),(106453/125000)⟩
  tangent := ⟨103254,18259,123420⟩
}
theorem cell0309_valid : cell0309.Valid where
  arc := arc043_valid
  norm := norm0309_valid
  time := time0309_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch027
import all Strichartz.RadialEndpoint30NormBatch027
public import Strichartz.RadialAssembly30TimeBatch027
import all Strichartz.RadialAssembly30TimeBatch027

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0270 : CellCertificate := {
  arc := arc021
  norm := norm0270
  time := time0270
  geometry := ⟨(1/2),(327993/500000),(959479/1000000),(430053/500000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0270_valid : cell0270.Valid where
  arc := arc021_valid
  norm := norm0270_valid
  time := time0270_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0271 : CellCertificate := {
  arc := arc027
  norm := norm0271
  time := time0271
  geometry := ⟨(21/40),(363519/500000),(960259/1000000),(849903/1000000)⟩
  tangent := ⟨103266,18264,123411⟩
}
theorem cell0271_valid : cell0271.Valid where
  arc := arc027_valid
  norm := norm0271_valid
  time := time0271_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0272 : CellCertificate := {
  arc := arc039
  norm := norm0272
  time := time0272
  geometry := ⟨(11/20),(363519/500000),(960259/1000000),(849903/1000000)⟩
  tangent := ⟨103266,18264,123411⟩
}
theorem cell0272_valid : cell0272.Valid where
  arc := arc039_valid
  norm := norm0272_valid
  time := time0272_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0273 : CellCertificate := {
  arc := arc069
  norm := norm0273
  time := time0273
  geometry := ⟨(23/40),(380841/500000),(957963/1000000),(843587/1000000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0273_valid : cell0273.Valid where
  arc := arc069_valid
  norm := norm0273_valid
  time := time0273_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0274 : CellCertificate := {
  arc := arc087
  norm := norm0274
  time := time0274
  geometry := ⟨(3/5),(380841/500000),(957963/1000000),(843587/1000000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0274_valid : cell0274.Valid where
  arc := arc087_valid
  norm := norm0274_valid
  time := time0274_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0275 : CellCertificate := {
  arc := arc095
  norm := norm0275
  time := time0275
  geometry := ⟨(16/25),(198479/250000),(953457/1000000),(209673/250000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0275_valid : cell0275.Valid where
  arc := arc095_valid
  norm := norm0275_valid
  time := time0275_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0276 : CellCertificate := {
  arc := arc102
  norm := norm0276
  time := time0276
  geometry := ⟨(17/25),(198479/250000),(953457/1000000),(209673/250000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0276_valid : cell0276.Valid where
  arc := arc102_valid
  norm := norm0276_valid
  time := time0276_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0277 : CellCertificate := {
  arc := arc105
  norm := norm0277
  time := time0277
  geometry := ⟨(4/5),(420983/500000),(472329/500000),(836333/1000000)⟩
  tangent := ⟨103239,18253,123432⟩
}
theorem cell0277_valid : cell0277.Valid where
  arc := arc105_valid
  norm := norm0277_valid
  time := time0277_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0278 : CellCertificate := {
  arc := arc107
  norm := norm0278
  time := time0278
  geometry := ⟨1,(69/100),(116331/125000),(1681/2000)⟩
  tangent := ⟨101714,17638,124595⟩
}
theorem cell0278_valid : cell0278.Valid where
  arc := arc107_valid
  norm := norm0278_valid
  time := time0278_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0279 : CellCertificate := {
  arc := arc000
  norm := norm0279
  time := time0279
  geometry := ⟨(41/100),(296299/500000),(181767/200000),(866087/1000000)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0279_valid : cell0279.Valid where
  arc := arc000_valid
  norm := norm0279_valid
  time := time0279_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

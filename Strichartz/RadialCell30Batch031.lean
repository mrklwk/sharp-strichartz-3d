module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch031
import all Strichartz.RadialEndpoint30NormBatch031
public import Strichartz.RadialAssembly30TimeBatch031
import all Strichartz.RadialAssembly30TimeBatch031

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0310 : CellCertificate := {
  arc := arc047
  norm := norm0310
  time := time0310
  geometry := ⟨(27031/50000),(365117/500000),(960249/1000000),(106453/125000)⟩
  tangent := ⟨103254,18259,123420⟩
}
theorem cell0310_valid : cell0310.Valid where
  arc := arc047_valid
  norm := norm0310_valid
  time := time0310_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0311 : CellCertificate := {
  arc := arc049
  norm := norm0311
  time := time0311
  geometry := ⟨(87/160),(365117/500000),(960249/1000000),(106453/125000)⟩
  tangent := ⟨103254,18259,123420⟩
}
theorem cell0311_valid : cell0311.Valid where
  arc := arc049_valid
  norm := norm0311_valid
  time := time0311_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0312 : CellCertificate := {
  arc := arc053
  norm := norm0312
  time := time0312
  geometry := ⟨(54687/100000),(365117/500000),(960249/1000000),(106453/125000)⟩
  tangent := ⟨103254,18259,123420⟩
}
theorem cell0312_valid : cell0312.Valid where
  arc := arc053_valid
  norm := norm0312_valid
  time := time0312_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0313 : CellCertificate := {
  arc := arc059
  norm := norm0313
  time := time0313
  geometry := ⟨(11/20),(365117/500000),(960249/1000000),(106453/125000)⟩
  tangent := ⟨103254,18259,123420⟩
}
theorem cell0313_valid : cell0313.Valid where
  arc := arc059_valid
  norm := norm0313_valid
  time := time0313_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0314 : CellCertificate := {
  arc := arc069
  norm := norm0314
  time := time0314
  geometry := ⟨(89/160),(381967/500000),(191581/200000),(845457/1000000)⟩
  tangent := ⟨103255,18259,123421⟩
}
theorem cell0314_valid : cell0314.Valid where
  arc := arc069_valid
  norm := norm0314_valid
  time := time0314_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0315 : CellCertificate := {
  arc := arc078
  norm := norm0315
  time := time0315
  geometry := ⟨(9/16),(381967/500000),(191581/200000),(845457/1000000)⟩
  tangent := ⟨103255,18259,123421⟩
}
theorem cell0315_valid : cell0315.Valid where
  arc := arc078_valid
  norm := norm0315_valid
  time := time0315_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0316 : CellCertificate := {
  arc := arc082
  norm := norm0316
  time := time0316
  geometry := ⟨(91/160),(381967/500000),(191581/200000),(845457/1000000)⟩
  tangent := ⟨103255,18259,123421⟩
}
theorem cell0316_valid : cell0316.Valid where
  arc := arc082_valid
  norm := norm0316_valid
  time := time0316_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0317 : CellCertificate := {
  arc := arc085
  norm := norm0317
  time := time0317
  geometry := ⟨(23/40),(381967/500000),(191581/200000),(845457/1000000)⟩
  tangent := ⟨103255,18259,123421⟩
}
theorem cell0317_valid : cell0317.Valid where
  arc := arc085_valid
  norm := norm0317_valid
  time := time0317_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0318 : CellCertificate := {
  arc := arc087
  norm := norm0318
  time := time0318
  geometry := ⟨(93/160),(381967/500000),(191581/200000),(845457/1000000)⟩
  tangent := ⟨103255,18259,123421⟩
}
theorem cell0318_valid : cell0318.Valid where
  arc := arc087_valid
  norm := norm0318_valid
  time := time0318_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0319 : CellCertificate := {
  arc := arc089
  norm := norm0319
  time := time0319
  geometry := ⟨(47/80),(381967/500000),(191581/200000),(845457/1000000)⟩
  tangent := ⟨103255,18259,123421⟩
}
theorem cell0319_valid : cell0319.Valid where
  arc := arc089_valid
  norm := norm0319_valid
  time := time0319_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch019
import all Strichartz.RadialEndpoint30NormBatch019
public import Strichartz.RadialAssembly30TimeBatch019
import all Strichartz.RadialAssembly30TimeBatch019

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0190 : CellCertificate := {
  arc := arc105
  norm := norm0190
  time := time0190
  geometry := ⟨(4/5),(207853/250000),(118353/125000),(413291/500000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0190_valid : cell0190.Valid where
  arc := arc105_valid
  norm := norm0190_valid
  time := time0190_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0191 : CellCertificate := {
  arc := arc107
  norm := norm0191
  time := time0191
  geometry := ⟨1,(69/100),(933151/1000000),(830217/1000000)⟩
  tangent := ⟨103261,18262,123415⟩
}
theorem cell0191_valid : cell0191.Valid where
  arc := arc107_valid
  norm := norm0191_valid
  time := time0191_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0192 : CellCertificate := {
  arc := arc000
  norm := norm0192
  time := time0192
  geometry := ⟨(41/100),(291773/500000),(403731/500000),(859689/1000000)⟩
  tangent := ⟨103242,18254,123430⟩
}
theorem cell0192_valid : cell0192.Valid where
  arc := arc000_valid
  norm := norm0192_valid
  time := time0192_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0193 : CellCertificate := {
  arc := arc009
  norm := norm0193
  time := time0193
  geometry := ⟨(23/50),(13917/25000),(18857/20000),(173461/200000)⟩
  tangent := ⟨103266,18264,123411⟩
}
theorem cell0193_valid : cell0193.Valid where
  arc := arc009_valid
  norm := norm0193_valid
  time := time0193_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0194 : CellCertificate := {
  arc := arc017
  norm := norm0194
  time := time0194
  geometry := ⟨(1/2),(124131/200000),(479659/500000),(42767/50000)⟩
  tangent := ⟨103256,18260,123418⟩
}
theorem cell0194_valid : cell0194.Valid where
  arc := arc017_valid
  norm := norm0194_valid
  time := time0194_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0195 : CellCertificate := {
  arc := arc027
  norm := norm0195
  time := time0195
  geometry := ⟨(11/20),(353903/500000),(48059/50000),(421487/500000)⟩
  tangent := ⟨103279,18269,123402⟩
}
theorem cell0195_valid : cell0195.Valid where
  arc := arc027_valid
  norm := norm0195_valid
  time := time0195_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0196 : CellCertificate := {
  arc := arc069
  norm := norm0196
  time := time0196
  geometry := ⟨(3/5),(187009/250000),(239807/250000),(417927/500000)⟩
  tangent := ⟨103278,18269,123402⟩
}
theorem cell0196_valid : cell0196.Valid where
  arc := arc069_valid
  norm := norm0196_valid
  time := time0196_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0197 : CellCertificate := {
  arc := arc095
  norm := norm0197
  time := time0197
  geometry := ⟨(17/25),(782657/1000000),(954939/1000000),(830483/1000000)⟩
  tangent := ⟨103281,18270,123400⟩
}
theorem cell0197_valid : cell0197.Valid where
  arc := arc095_valid
  norm := norm0197_valid
  time := time0197_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0198 : CellCertificate := {
  arc := arc105
  norm := norm0198
  time := time0198
  geometry := ⟨(4/5),(10409/12500),(236603/250000),(827497/1000000)⟩
  tangent := ⟨103277,18268,123404⟩
}
theorem cell0198_valid : cell0198.Valid where
  arc := arc105_valid
  norm := norm0198_valid
  time := time0198_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0199 : CellCertificate := {
  arc := arc107
  norm := norm0199
  time := time0199
  geometry := ⟨1,(69/100),(932661/1000000),(831197/1000000)⟩
  tangent := ⟨103273,18266,123408⟩
}
theorem cell0199_valid : cell0199.Valid where
  arc := arc107_valid
  norm := norm0199_valid
  time := time0199_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch028
import all Strichartz.RadialEndpoint30NormBatch028
public import Strichartz.RadialAssembly30TimeBatch028
import all Strichartz.RadialAssembly30TimeBatch028

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0280 : CellCertificate := {
  arc := arc009
  norm := norm0280
  time := time0280
  geometry := ⟨(23/50),(556663/1000000),(948537/1000000),(876889/1000000)⟩
  tangent := ⟨104885,18926,122205⟩
}
theorem cell0280_valid : cell0280.Valid where
  arc := arc009_valid
  norm := norm0280_valid
  time := time0280_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0281 : CellCertificate := {
  arc := arc017
  norm := norm0281
  time := time0281
  geometry := ⟨(12/25),(659159/1000000),(119947/125000),(860879/1000000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0281_valid : cell0281.Valid where
  arc := arc017_valid
  norm := norm0281_valid
  time := time0281_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0282 : CellCertificate := {
  arc := arc021
  norm := norm0282
  time := time0282
  geometry := ⟨(1/2),(659159/1000000),(119947/125000),(860879/1000000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0282_valid : cell0282.Valid where
  arc := arc021_valid
  norm := norm0282_valid
  time := time0282_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0283 : CellCertificate := {
  arc := arc027
  norm := norm0283
  time := time0283
  geometry := ⟨(41/80),(145671/200000),(192047/200000),(850819/1000000)⟩
  tangent := ⟨103259,18261,123417⟩
}
theorem cell0283_valid : cell0283.Valid where
  arc := arc027_valid
  norm := norm0283_valid
  time := time0283_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0284 : CellCertificate := {
  arc := arc035
  norm := norm0284
  time := time0284
  geometry := ⟨(21/40),(145671/200000),(192047/200000),(850819/1000000)⟩
  tangent := ⟨103259,18261,123417⟩
}
theorem cell0284_valid : cell0284.Valid where
  arc := arc035_valid
  norm := norm0284_valid
  time := time0284_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0285 : CellCertificate := {
  arc := arc039
  norm := norm0285
  time := time0285
  geometry := ⟨(43/80),(145671/200000),(192047/200000),(850819/1000000)⟩
  tangent := ⟨103259,18261,123417⟩
}
theorem cell0285_valid : cell0285.Valid where
  arc := arc039_valid
  norm := norm0285_valid
  time := time0285_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0286 : CellCertificate := {
  arc := arc047
  norm := norm0286
  time := time0286
  geometry := ⟨(11/20),(145671/200000),(192047/200000),(850819/1000000)⟩
  tangent := ⟨103259,18261,123417⟩
}
theorem cell0286_valid : cell0286.Valid where
  arc := arc047_valid
  norm := norm0286_valid
  time := time0286_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0287 : CellCertificate := {
  arc := arc069
  norm := norm0287
  time := time0287
  geometry := ⟨(9/16),(30507/40000),(957943/1000000),(844483/1000000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0287_valid : cell0287.Valid where
  arc := arc069_valid
  norm := norm0287_valid
  time := time0287_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0288 : CellCertificate := {
  arc := arc082
  norm := norm0288
  time := time0288
  geometry := ⟨(23/40),(30507/40000),(957943/1000000),(844483/1000000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0288_valid : cell0288.Valid where
  arc := arc082_valid
  norm := norm0288_valid
  time := time0288_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0289 : CellCertificate := {
  arc := arc087
  norm := norm0289
  time := time0289
  geometry := ⟨(47/80),(30507/40000),(957943/1000000),(844483/1000000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0289_valid : cell0289.Valid where
  arc := arc087_valid
  norm := norm0289_valid
  time := time0289_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

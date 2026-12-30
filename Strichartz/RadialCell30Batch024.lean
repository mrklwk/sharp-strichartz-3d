module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch024
import all Strichartz.RadialEndpoint30NormBatch024
public import Strichartz.RadialAssembly30TimeBatch024
import all Strichartz.RadialAssembly30TimeBatch024

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0240 : CellCertificate := {
  arc := arc000
  norm := norm0240
  time := time0240
  geometry := ⟨(41/100),(295061/500000),(205087/250000),(867343/1000000)⟩
  tangent := ⟨104788,18887,122274⟩
}
theorem cell0240_valid : cell0240.Valid where
  arc := arc000_valid
  norm := norm0240_valid
  time := time0240_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0241 : CellCertificate := {
  arc := arc009
  norm := norm0241
  time := time0241
  geometry := ⟨(23/50),(139061/250000),(946357/1000000),(218213/250000)⟩
  tangent := ⟨104882,18925,122206⟩
}
theorem cell0241_valid : cell0241.Valid where
  arc := arc009_valid
  norm := norm0241_valid
  time := time0241_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0242 : CellCertificate := {
  arc := arc017
  norm := norm0242
  time := time0242
  geometry := ⟨(1/2),(161751/250000),(959269/1000000),(85813/100000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0242_valid : cell0242.Valid where
  arc := arc017_valid
  norm := norm0242_valid
  time := time0242_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0243 : CellCertificate := {
  arc := arc027
  norm := norm0243
  time := time0243
  geometry := ⟨(11/20),(361009/500000),(480161/500000),(10591/12500)⟩
  tangent := ⟨103277,18268,123404⟩
}
theorem cell0243_valid : cell0243.Valid where
  arc := arc027_valid
  norm := norm0243_valid
  time := time0243_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0244 : CellCertificate := {
  arc := arc069
  norm := norm0244
  time := time0244
  geometry := ⟨(3/5),(75797/100000),(23953/25000),(840799/1000000)⟩
  tangent := ⟨103265,18263,123414⟩
}
theorem cell0244_valid : cell0244.Valid where
  arc := arc069_valid
  norm := norm0244_valid
  time := time0244_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0245 : CellCertificate := {
  arc := arc095
  norm := norm0245
  time := time0245
  geometry := ⟨(17/25),(395397/500000),(953679/1000000),(167163/200000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0245_valid : cell0245.Valid where
  arc := arc095_valid
  norm := norm0245_valid
  time := time0245_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0246 : CellCertificate := {
  arc := arc105
  norm := norm0246
  time := time0246
  geometry := ⟨(4/5),(209741/250000),(118121/125000),(833291/1000000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0246_valid : cell0246.Valid where
  arc := arc105_valid
  norm := norm0246_valid
  time := time0246_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0247 : CellCertificate := {
  arc := arc107
  norm := norm0247
  time := time0247
  geometry := ⟨1,(69/100),(232763/250000),(209333/250000)⟩
  tangent := ⟨102779,18068,123776⟩
}
theorem cell0247_valid : cell0247.Valid where
  arc := arc107_valid
  norm := norm0247_valid
  time := time0247_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0248 : CellCertificate := {
  arc := arc000
  norm := norm0248
  time := time0248
  geometry := ⟨(41/100),(73909/125000),(41049/50000),(434281/500000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0248_valid : cell0248.Valid where
  arc := arc000_valid
  norm := norm0248_valid
  time := time0248_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0249 : CellCertificate := {
  arc := arc009
  norm := norm0249
  time := time0249
  geometry := ⟨(23/50),(556651/1000000),(47347/50000),(874017/1000000)⟩
  tangent := ⟨104876,18923,122209⟩
}
theorem cell0249_valid : cell0249.Valid where
  arc := arc009_valid
  norm := norm0249_valid
  time := time0249_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

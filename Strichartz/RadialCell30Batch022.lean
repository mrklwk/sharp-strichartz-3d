module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch022
import all Strichartz.RadialEndpoint30NormBatch022
public import Strichartz.RadialAssembly30TimeBatch022
import all Strichartz.RadialAssembly30TimeBatch022

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0220 : CellCertificate := {
  arc := arc069
  norm := norm0220
  time := time0220
  geometry := ⟨(3/5),(377023/500000),(958329/1000000),(209563/250000)⟩
  tangent := ⟨104357,18711,122589⟩
}
theorem cell0220_valid : cell0220.Valid where
  arc := arc069_valid
  norm := norm0220_valid
  time := time0220_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0221 : CellCertificate := {
  arc := arc095
  norm := norm0221
  time := time0221
  geometry := ⟨(17/25),(787271/1000000),(953969/1000000),(833057/1000000)⟩
  tangent := ⟨103345,18296,123352⟩
}
theorem cell0221_valid : cell0221.Valid where
  arc := arc095_valid
  norm := norm0221_valid
  time := time0221_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0222 : CellCertificate := {
  arc := arc105
  norm := norm0222
  time := time0222
  geometry := ⟨(4/5),(167153/200000),(29543/31250),(12973/15625)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0222_valid : cell0222.Valid where
  arc := arc105_valid
  norm := norm0222_valid
  time := time0222_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0223 : CellCertificate := {
  arc := arc107
  norm := norm0223
  time := time0223
  geometry := ⟨1,(69/100),(232897/250000),(834191/1000000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0223_valid : cell0223.Valid where
  arc := arc107_valid
  norm := norm0223_valid
  time := time0223_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0224 : CellCertificate := {
  arc := arc000
  norm := norm0224
  time := time0224
  geometry := ⟨(41/100),(588431/1000000),(162221/200000),(432193/500000)⟩
  tangent := ⟨103266,18264,123411⟩
}
theorem cell0224_valid : cell0224.Valid where
  arc := arc000_valid
  norm := norm0224_valid
  time := time0224_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0225 : CellCertificate := {
  arc := arc009
  norm := norm0225
  time := time0225
  geometry := ⟨(23/50),(11121/20000),(945331/1000000),(871131/1000000)⟩
  tangent := ⟨104864,18918,122218⟩
}
theorem cell0225_valid : cell0225.Valid where
  arc := arc009_valid
  norm := norm0225_valid
  time := time0225_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0226 : CellCertificate := {
  arc := arc017
  norm := norm0226
  time := time0226
  geometry := ⟨(1/2),(80021/125000),(959113/1000000),(214243/250000)⟩
  tangent := ⟨104612,18815,122403⟩
}
theorem cell0226_valid : cell0226.Valid where
  arc := arc017_valid
  norm := norm0226_valid
  time := time0226_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0227 : CellCertificate := {
  arc := arc027
  norm := norm0227
  time := time0227
  geometry := ⟨(11/20),(359173/500000),(7683/8000),(845791/1000000)⟩
  tangent := ⟨103427,18330,123288⟩
}
theorem cell0227_valid : cell0227.Valid where
  arc := arc027_valid
  norm := norm0227_valid
  time := time0227_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0228 : CellCertificate := {
  arc := arc069
  norm := norm0228
  time := time0228
  geometry := ⟨(3/5),(30213/40000),(59891/62500),(839087/1000000)⟩
  tangent := ⟨103276,18268,123404⟩
}
theorem cell0228_valid : cell0228.Valid where
  arc := arc069_valid
  norm := norm0228_valid
  time := time0228_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0229 : CellCertificate := {
  arc := arc095
  norm := norm0229
  time := time0229
  geometry := ⟨(17/25),(394267/500000),(476923/500000),(416983/500000)⟩
  tangent := ⟨103284,18271,123398⟩
}
theorem cell0229_valid : cell0229.Valid where
  arc := arc095_valid
  norm := norm0229_valid
  time := time0229_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

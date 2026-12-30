module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch093
import all Strichartz.RadialEndpoint30NormBatch093
public import Strichartz.RadialAssembly30TimeBatch093
import all Strichartz.RadialAssembly30TimeBatch093

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0930 : CellCertificate := {
  arc := arc098
  norm := norm0930
  time := time0930
  geometry := ⟨(31/50),(805309/1000000),(953313/1000000),(851423/1000000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell0930_valid : cell0930.Valid where
  arc := arc098_valid
  norm := norm0930_valid
  time := time0930_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0931 : CellCertificate := {
  arc := arc100
  norm := norm0931
  time := time0931
  geometry := ⟨(16/25),(805309/1000000),(953313/1000000),(851423/1000000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell0931_valid : cell0931.Valid where
  arc := arc100_valid
  norm := norm0931_valid
  time := time0931_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0932 : CellCertificate := {
  arc := arc102
  norm := norm0932
  time := time0932
  geometry := ⟨(33/50),(805309/1000000),(953313/1000000),(851423/1000000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell0932_valid : cell0932.Valid where
  arc := arc102_valid
  norm := norm0932_valid
  time := time0932_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0933 : CellCertificate := {
  arc := arc104
  norm := norm0933
  time := time0933
  geometry := ⟨(17/25),(805309/1000000),(953313/1000000),(851423/1000000)⟩
  tangent := ⟨129719,30168,106548⟩
}
theorem cell0933_valid : cell0933.Valid where
  arc := arc104_valid
  norm := norm0933_valid
  time := time0933_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0934 : CellCertificate := {
  arc := arc105
  norm := norm0934
  time := time0934
  geometry := ⟨(37/50),(850993/1000000),(944311/1000000),(849671/1000000)⟩
  tangent := ⟨128220,29442,107359⟩
}
theorem cell0934_valid : cell0934.Valid where
  arc := arc105_valid
  norm := norm0934_valid
  time := time0934_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0935 : CellCertificate := {
  arc := arc106
  norm := norm0935
  time := time0935
  geometry := ⟨(4/5),(850993/1000000),(944311/1000000),(849671/1000000)⟩
  tangent := ⟨128220,29442,107359⟩
}
theorem cell0935_valid : cell0935.Valid where
  arc := arc106_valid
  norm := norm0935_valid
  time := time0935_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0936 : CellCertificate := {
  arc := arc107
  norm := norm0936
  time := time0936
  geometry := ⟨1,(69/100),(116267/125000),(85429/100000)⟩
  tangent := ⟨127803,29239,107591⟩
}
theorem cell0936_valid : cell0936.Valid where
  arc := arc107_valid
  norm := norm0936_valid
  time := time0936_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0937 : CellCertificate := {
  arc := arc000
  norm := norm0937
  time := time0937
  geometry := ⟨(41/200),(263437/500000),(963531/1000000),(425769/500000)⟩
  tangent := ⟨111484,21726,117544⟩
}
theorem cell0937_valid : cell0937.Valid where
  arc := arc000_valid
  norm := norm0937_valid
  time := time0937_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0938 : CellCertificate := {
  arc := arc004
  norm := norm0938
  time := time0938
  geometry := ⟨(41/100),(263437/500000),(963531/1000000),(425769/500000)⟩
  tangent := ⟨111484,21726,117544⟩
}
theorem cell0938_valid : cell0938.Valid where
  arc := arc004_valid
  norm := norm0938_valid
  time := time0938_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0939 : CellCertificate := {
  arc := arc009
  norm := norm0939
  time := time0939
  geometry := ⟨(87/200),(563647/1000000),(479477/500000),(218879/250000)⟩
  tangent := ⟨125873,28312,108667⟩
}
theorem cell0939_valid : cell0939.Valid where
  arc := arc009_valid
  norm := norm0939_valid
  time := time0939_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

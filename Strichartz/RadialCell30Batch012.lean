module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch012
import all Strichartz.RadialEndpoint30NormBatch012
public import Strichartz.RadialAssembly30TimeBatch012
import all Strichartz.RadialAssembly30TimeBatch012

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0120 : CellCertificate := {
  arc := arc000
  norm := norm0120
  time := time0120
  geometry := ⟨(41/100),(577683/1000000),(781109/1000000),(16441/20000)⟩
  tangent := ⟨173731,53259,87556⟩
}
theorem cell0120_valid : cell0120.Valid where
  arc := arc000_valid
  norm := norm0120_valid
  time := time0120_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0121 : CellCertificate := {
  arc := arc009
  norm := norm0121
  time := time0121
  geometry := ⟨(23/50),(112369/200000),(877623/1000000),(171447/200000)⟩
  tangent := ⟨101676,17622,124627⟩
}
theorem cell0121_valid : cell0121.Valid where
  arc := arc009_valid
  norm := norm0121_valid
  time := time0121_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0122 : CellCertificate := {
  arc := arc017
  norm := norm0122
  time := time0122
  geometry := ⟨(1/2),(572077/1000000),(479557/500000),(853259/1000000)⟩
  tangent := ⟨101650,17612,124646⟩
}
theorem cell0122_valid : cell0122.Valid where
  arc := arc017_valid
  norm := norm0122_valid
  time := time0122_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0123 : CellCertificate := {
  arc := arc027
  norm := norm0123
  time := time0123
  geometry := ⟨(11/20),(42543/62500),(192587/200000),(838147/1000000)⟩
  tangent := ⟨101672,17621,124628⟩
}
theorem cell0123_valid : cell0123.Valid where
  arc := arc027_valid
  norm := norm0123_valid
  time := time0123_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0124 : CellCertificate := {
  arc := arc069
  norm := norm0124
  time := time0124
  geometry := ⟨(3/5),(729557/1000000),(961681/1000000),(829761/1000000)⟩
  tangent := ⟨101694,17630,124611⟩
}
theorem cell0124_valid : cell0124.Valid where
  arc := arc069_valid
  norm := norm0124_valid
  time := time0124_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0125 : CellCertificate := {
  arc := arc095
  norm := norm0125
  time := time0125
  geometry := ⟨(17/25),(3839/5000),(14966/15625),(164739/200000)⟩
  tangent := ⟨101718,17639,124594⟩
}
theorem cell0125_valid : cell0125.Valid where
  arc := arc095_valid
  norm := norm0125_valid
  time := time0125_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0126 : CellCertificate := {
  arc := arc105
  norm := norm0126
  time := time0126
  geometry := ⟨(4/5),(410539/500000),(949781/1000000),(410039/500000)⟩
  tangent := ⟨101670,17620,124631⟩
}
theorem cell0126_valid : cell0126.Valid where
  arc := arc105_valid
  norm := norm0126_valid
  time := time0126_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0127 : CellCertificate := {
  arc := arc107
  norm := norm0127
  time := time0127
  geometry := ⟨1,(138667/200000),(936721/1000000),(823251/1000000)⟩
  tangent := ⟨101679,17623,124625⟩
}
theorem cell0127_valid : cell0127.Valid where
  arc := arc107_valid
  norm := norm0127_valid
  time := time0127_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0128 : CellCertificate := {
  arc := arc000
  norm := norm0128
  time := time0128
  geometry := ⟨(41/100),(288787/500000),(25587/31250),(205713/250000)⟩
  tangent := ⟨142118,36379,100306⟩
}
theorem cell0128_valid : cell0128.Valid where
  arc := arc000_valid
  norm := norm0128_valid
  time := time0128_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0129 : CellCertificate := {
  arc := arc009
  norm := norm0129
  time := time0129
  geometry := ⟨(23/50),(560611/1000000),(175797/200000),(171659/200000)⟩
  tangent := ⟨101677,17623,124625⟩
}
theorem cell0129_valid : cell0129.Valid where
  arc := arc009_valid
  norm := norm0129_valid
  time := time0129_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

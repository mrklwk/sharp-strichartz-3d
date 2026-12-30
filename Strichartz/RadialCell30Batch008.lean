module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch008
import all Strichartz.RadialEndpoint30NormBatch008
public import Strichartz.RadialAssembly30TimeBatch008
import all Strichartz.RadialAssembly30TimeBatch008

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0080 : CellCertificate := {
  arc := arc000
  norm := norm0080
  time := time0080
  geometry := ⟨(41/100),(288813/500000),(757359/1000000),(412573/500000)⟩
  tangent := ⟨267000,103628,64101⟩
}
theorem cell0080_valid : cell0080.Valid where
  arc := arc000_valid
  norm := norm0080_valid
  time := time0080_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0081 : CellCertificate := {
  arc := arc009
  norm := norm0081
  time := time0081
  geometry := ⟨(23/50),(564977/1000000),(21933/25000),(53383/62500)⟩
  tangent := ⟨99936,16932,125986⟩
}
theorem cell0081_valid : cell0081.Valid where
  arc := arc009_valid
  norm := norm0081_valid
  time := time0081_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0082 : CellCertificate := {
  arc := arc017
  norm := norm0082
  time := time0082
  geometry := ⟨(1/2),(53731/100000),(479133/500000),(426401/500000)⟩
  tangent := ⟨100138,17011,125828⟩
}
theorem cell0082_valid : cell0082.Valid where
  arc := arc017_valid
  norm := norm0082_valid
  time := time0082_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0083 : CellCertificate := {
  arc := arc027
  norm := norm0083
  time := time0083
  geometry := ⟨(11/20),(165661/250000),(963771/1000000),(83607/100000)⟩
  tangent := ⟨100104,16998,125853⟩
}
theorem cell0083_valid : cell0083.Valid where
  arc := arc027_valid
  norm := norm0083_valid
  time := time0083_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0084 : CellCertificate := {
  arc := arc069
  norm := norm0084
  time := time0084
  geometry := ⟨(3/5),(179403/250000),(19261/20000),(33073/40000)⟩
  tangent := ⟨100106,16999,125851⟩
}
theorem cell0084_valid : cell0084.Valid where
  arc := arc069_valid
  norm := norm0084_valid
  time := time0084_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0085 : CellCertificate := {
  arc := arc095
  norm := norm0085
  time := time0085
  geometry := ⟨(17/25),(758433/1000000),(959407/1000000),(102543/125000)⟩
  tangent := ⟨100113,17001,125848⟩
}
theorem cell0085_valid : cell0085.Valid where
  arc := arc095_valid
  norm := norm0085_valid
  time := time0085_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0086 : CellCertificate := {
  arc := arc105
  norm := norm0086
  time := time0086
  geometry := ⟨(4/5),(32557/40000),(951687/1000000),(408109/500000)⟩
  tangent := ⟨100107,16999,125851⟩
}
theorem cell0086_valid : cell0086.Valid where
  arc := arc105_valid
  norm := norm0086_valid
  time := time0086_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0087 : CellCertificate := {
  arc := arc107
  norm := norm0087
  time := time0087
  geometry := ⟨1,(695241/1000000),(469503/500000),(204751/250000)⟩
  tangent := ⟨100109,17000,125849⟩
}
theorem cell0087_valid : cell0087.Valid where
  arc := arc107_valid
  norm := norm0087_valid
  time := time0087_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0088 : CellCertificate := {
  arc := arc000
  norm := norm0088
  time := time0088
  geometry := ⟨(41/100),(72203/125000),(758121/1000000),(824823/1000000)⟩
  tangent := ⟨267000,103628,64101⟩
}
theorem cell0088_valid : cell0088.Valid where
  arc := arc000_valid
  norm := norm0088_valid
  time := time0088_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0089 : CellCertificate := {
  arc := arc009
  norm := norm0089
  time := time0089
  geometry := ⟨(23/50),(141159/250000),(876041/1000000),(427021/500000)⟩
  tangent := ⟨100099,16996,125857⟩
}
theorem cell0089_valid : cell0089.Valid where
  arc := arc009_valid
  norm := norm0089_valid
  time := time0089_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

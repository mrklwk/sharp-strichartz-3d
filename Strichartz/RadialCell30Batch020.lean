module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch020
import all Strichartz.RadialEndpoint30NormBatch020
public import Strichartz.RadialAssembly30TimeBatch020
import all Strichartz.RadialAssembly30TimeBatch020

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0200 : CellCertificate := {
  arc := arc000
  norm := norm0200
  time := time0200
  geometry := ⟨(41/100),(584621/1000000),(25261/31250),(26901/31250)⟩
  tangent := ⟨103254,18259,123420⟩
}
theorem cell0200_valid : cell0200.Valid where
  arc := arc000_valid
  norm := norm0200_valid
  time := time0200_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0201 : CellCertificate := {
  arc := arc009
  norm := norm0201
  time := time0201
  geometry := ⟨(23/50),(556749/1000000),(235873/250000),(867663/1000000)⟩
  tangent := ⟨103277,18268,123404⟩
}
theorem cell0201_valid : cell0201.Valid where
  arc := arc009_valid
  norm := norm0201_valid
  time := time0201_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0202 : CellCertificate := {
  arc := arc017
  norm := norm0202
  time := time0202
  geometry := ⟨(1/2),(312977/500000),(959273/1000000),(34227/40000)⟩
  tangent := ⟨103312,18282,123378⟩
}
theorem cell0202_valid : cell0202.Valid where
  arc := arc017_valid
  norm := norm0202_valid
  time := time0202_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0203 : CellCertificate := {
  arc := arc027
  norm := norm0203
  time := time0203
  geometry := ⟨(11/20),(44439/62500),(960931/1000000),(843617/1000000)⟩
  tangent := ⟨103299,18277,123387⟩
}
theorem cell0203_valid : cell0203.Valid where
  arc := arc027_valid
  norm := norm0203_valid
  time := time0203_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0204 : CellCertificate := {
  arc := arc069
  norm := norm0204
  time := time0204
  geometry := ⟨(3/5),(750261/1000000),(479461/500000),(167341/200000)⟩
  tangent := ⟨103305,18280,123381⟩
}
theorem cell0204_valid : cell0204.Valid where
  arc := arc069_valid
  norm := norm0204_valid
  time := time0204_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0205 : CellCertificate := {
  arc := arc095
  norm := norm0205
  time := time0205
  geometry := ⟨(17/25),(784137/1000000),(954599/1000000),(831291/1000000)⟩
  tangent := ⟨103311,18282,123378⟩
}
theorem cell0205_valid : cell0205.Valid where
  arc := arc095_valid
  norm := norm0205_valid
  time := time0205_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0206 : CellCertificate := {
  arc := arc105
  norm := norm0206
  time := time0206
  geometry := ⟨(4/5),(166811/200000),(473/500),(103553/125000)⟩
  tangent := ⟨103276,18268,123404⟩
}
theorem cell0206_valid : cell0206.Valid where
  arc := arc105_valid
  norm := norm0206_valid
  time := time0206_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0207 : CellCertificate := {
  arc := arc107
  norm := norm0207
  time := time0207
  geometry := ⟨1,(69/100),(2913/3125),(416093/500000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0207_valid : cell0207.Valid where
  arc := arc107_valid
  norm := norm0207_valid
  time := time0207_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0208 : CellCertificate := {
  arc := arc000
  norm := norm0208
  time := time0208
  geometry := ⟨(41/100),(292827/500000),(809283/1000000),(172399/200000)⟩
  tangent := ⟨103270,18265,123410⟩
}
theorem cell0208_valid : cell0208.Valid where
  arc := arc000_valid
  norm := norm0208_valid
  time := time0208_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0209 : CellCertificate := {
  arc := arc009
  norm := norm0209
  time := time0209
  geometry := ⟨(23/50),(139129/250000),(188811/200000),(868977/1000000)⟩
  tangent := ⟨103324,18287,123369⟩
}
theorem cell0209_valid : cell0209.Valid where
  arc := arc009_valid
  norm := norm0209_valid
  time := time0209_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

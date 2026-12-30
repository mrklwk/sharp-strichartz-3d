module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch011
import all Strichartz.RadialEndpoint30NormBatch011
public import Strichartz.RadialAssembly30TimeBatch011
import all Strichartz.RadialAssembly30TimeBatch011

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0110 : CellCertificate := {
  arc := arc105
  norm := norm0110
  time := time0110
  geometry := ⟨(4/5),(817657/1000000),(237633/250000),(818507/1000000)⟩
  tangent := ⟨101655,17614,124642⟩
}
theorem cell0110_valid : cell0110.Valid where
  arc := arc105_valid
  norm := norm0110_valid
  time := time0110_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0111 : CellCertificate := {
  arc := arc107
  norm := norm0111
  time := time0111
  geometry := ⟨1,(884131/1000000),(937607/1000000),(12838/15625)⟩
  tangent := ⟨101685,17626,124619⟩
}
theorem cell0111_valid : cell0111.Valid where
  arc := arc107_valid
  norm := norm0111_valid
  time := time0111_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0112 : CellCertificate := {
  arc := arc000
  norm := norm0112
  time := time0112
  geometry := ⟨(41/100),(144407/250000),(151387/200000),(410989/500000)⟩
  tangent := ⟨221575,79640,73727⟩
}
theorem cell0112_valid : cell0112.Valid where
  arc := arc000_valid
  norm := norm0112_valid
  time := time0112_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0113 : CellCertificate := {
  arc := arc009
  norm := norm0113
  time := time0113
  geometry := ⟨(23/50),(112447/200000),(87593/100000),(214049/250000)⟩
  tangent := ⟨100530,17167,125516⟩
}
theorem cell0113_valid : cell0113.Valid where
  arc := arc009_valid
  norm := norm0113_valid
  time := time0113_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0114 : CellCertificate := {
  arc := arc017
  norm := norm0114
  time := time0114
  geometry := ⟨(1/2),(565299/1000000),(479493/500000),(853153/1000000)⟩
  tangent := ⟨101625,17602,124665⟩
}
theorem cell0114_valid : cell0114.Valid where
  arc := arc017_valid
  norm := norm0114_valid
  time := time0114_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0115 : CellCertificate := {
  arc := arc027
  norm := norm0115
  time := time0115
  geometry := ⟨(11/20),(677609/1000000),(481557/500000),(418871/500000)⟩
  tangent := ⟨101650,17612,124646⟩
}
theorem cell0115_valid : cell0115.Valid where
  arc := arc027_valid
  norm := norm0115_valid
  time := time0115_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0116 : CellCertificate := {
  arc := arc069
  norm := norm0116
  time := time0116
  geometry := ⟨(3/5),(726891/1000000),(961917/1000000),(414541/500000)⟩
  tangent := ⟨101673,17621,124629⟩
}
theorem cell0116_valid : cell0116.Valid where
  arc := arc069_valid
  norm := norm0116_valid
  time := time0116_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0117 : CellCertificate := {
  arc := arc095
  norm := norm0117
  time := time0117
  geometry := ⟨(17/25),(765461/1000000),(119767/125000),(822989/1000000)⟩
  tangent := ⟨101667,17619,124632⟩
}
theorem cell0117_valid : cell0117.Valid where
  arc := arc095_valid
  norm := norm0117_valid
  time := time0117_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0118 : CellCertificate := {
  arc := arc105
  norm := norm0118
  time := time0118
  geometry := ⟨(4/5),(3279/4000),(237541/250000),(102419/125000)⟩
  tangent := ⟨101671,17620,124631⟩
}
theorem cell0118_valid : cell0118.Valid where
  arc := arc105_valid
  norm := norm0118_valid
  time := time0118_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0119 : CellCertificate := {
  arc := arc107
  norm := norm0119
  time := time0119
  geometry := ⟨1,(346779/500000),(234297/250000),(822367/1000000)⟩
  tangent := ⟨101664,17618,124634⟩
}
theorem cell0119_valid : cell0119.Valid where
  arc := arc107_valid
  norm := norm0119_valid
  time := time0119_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

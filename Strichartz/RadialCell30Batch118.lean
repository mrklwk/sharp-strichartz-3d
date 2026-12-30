module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch118
import all Strichartz.RadialEndpoint30NormBatch118
public import Strichartz.RadialAssembly30TimeBatch118
import all Strichartz.RadialAssembly30TimeBatch118

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1180 : CellCertificate := {
  arc := arc005
  norm := norm1180
  time := time1180
  geometry := ⟨(41/100),(8253/15625),(19293/20000),(214159/250000)⟩
  tangent := ⟨124018,27429,109727⟩
}
theorem cell1180_valid : cell1180.Valid where
  arc := arc005_valid
  norm := norm1180_valid
  time := time1180_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1181 : CellCertificate := {
  arc := arc009
  norm := norm1181
  time := time1181
  geometry := ⟨(87/200),(573089/1000000),(3002/3125),(219203/250000)⟩
  tangent := ⟨135650,33099,103456⟩
}
theorem cell1181_valid : cell1181.Valid where
  arc := arc009_valid
  norm := norm1181_valid
  time := time1181_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1182 : CellCertificate := {
  arc := arc012
  norm := norm1182
  time := time1182
  geometry := ⟨(179/400),(573089/1000000),(3002/3125),(219203/250000)⟩
  tangent := ⟨135650,33099,103456⟩
}
theorem cell1182_valid : cell1182.Valid where
  arc := arc012_valid
  norm := norm1182_valid
  time := time1182_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1183 : CellCertificate := {
  arc := arc014
  norm := norm1183
  time := time1183
  geometry := ⟨(23/50),(573089/1000000),(3002/3125),(219203/250000)⟩
  tangent := ⟨135650,33099,103456⟩
}
theorem cell1183_valid : cell1183.Valid where
  arc := arc014_valid
  norm := norm1183_valid
  time := time1183_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1184 : CellCertificate := {
  arc := arc017
  norm := norm1184
  time := time1184
  geometry := ⟨(93/200),(694189/1000000),(960871/1000000),(875159/1000000)⟩
  tangent := ⟨143808,37249,99518⟩
}
theorem cell1184_valid : cell1184.Valid where
  arc := arc017_valid
  norm := norm1184_valid
  time := time1184_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1185 : CellCertificate := {
  arc := arc018
  norm := norm1185
  time := time1185
  geometry := ⟨(47/100),(694189/1000000),(960871/1000000),(875159/1000000)⟩
  tangent := ⟨143808,37249,99518⟩
}
theorem cell1185_valid : cell1185.Valid where
  arc := arc018_valid
  norm := norm1185_valid
  time := time1185_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1186 : CellCertificate := {
  arc := arc019
  norm := norm1186
  time := time1186
  geometry := ⟨(19/40),(694189/1000000),(960871/1000000),(875159/1000000)⟩
  tangent := ⟨143808,37249,99518⟩
}
theorem cell1186_valid : cell1186.Valid where
  arc := arc019_valid
  norm := norm1186_valid
  time := time1186_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1187 : CellCertificate := {
  arc := arc020
  norm := norm1187
  time := time1187
  geometry := ⟨(12/25),(694189/1000000),(960871/1000000),(875159/1000000)⟩
  tangent := ⟨143808,37249,99518⟩
}
theorem cell1187_valid : cell1187.Valid where
  arc := arc020_valid
  norm := norm1187_valid
  time := time1187_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1188 : CellCertificate := {
  arc := arc021
  norm := norm1188
  time := time1188
  geometry := ⟨(97/200),(694189/1000000),(960871/1000000),(875159/1000000)⟩
  tangent := ⟨143808,37249,99518⟩
}
theorem cell1188_valid : cell1188.Valid where
  arc := arc021_valid
  norm := norm1188_valid
  time := time1188_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1189 : CellCertificate := {
  arc := arc022
  norm := norm1189
  time := time1189
  geometry := ⟨(49/100),(694189/1000000),(960871/1000000),(875159/1000000)⟩
  tangent := ⟨143808,37249,99518⟩
}
theorem cell1189_valid : cell1189.Valid where
  arc := arc022_valid
  norm := norm1189_valid
  time := time1189_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

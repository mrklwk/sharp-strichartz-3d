module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch218
import all Strichartz.RadialEndpoint30NormBatch218
public import Strichartz.RadialAssembly30TimeBatch218
import all Strichartz.RadialAssembly30TimeBatch218

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2180 : CellCertificate := {
  arc := arc010
  norm := norm2180
  time := time2180
  geometry := ⟨(87/200),(6549/10000),(973979/1000000),(172967/200000)⟩
  tangent := ⟨145444,38096,98768⟩
}
theorem cell2180_valid : cell2180.Valid where
  arc := arc010_valid
  norm := norm2180_valid
  time := time2180_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2181 : CellCertificate := {
  arc := arc012
  norm := norm2181
  time := time2181
  geometry := ⟨(353/800),(6549/10000),(973979/1000000),(172967/200000)⟩
  tangent := ⟨145444,38096,98768⟩
}
theorem cell2181_valid : cell2181.Valid where
  arc := arc012_valid
  norm := norm2181_valid
  time := time2181_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2182 : CellCertificate := {
  arc := arc013
  norm := norm2182
  time := time2182
  geometry := ⟨(179/400),(6549/10000),(973979/1000000),(172967/200000)⟩
  tangent := ⟨145444,38096,98768⟩
}
theorem cell2182_valid : cell2182.Valid where
  arc := arc013_valid
  norm := norm2182_valid
  time := time2182_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2183 : CellCertificate := {
  arc := arc014
  norm := norm2183
  time := time2183
  geometry := ⟨(363/800),(6549/10000),(973979/1000000),(172967/200000)⟩
  tangent := ⟨145444,38096,98768⟩
}
theorem cell2183_valid : cell2183.Valid where
  arc := arc014_valid
  norm := norm2183_valid
  time := time2183_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2184 : CellCertificate := {
  arc := arc015
  norm := norm2184
  time := time2184
  geometry := ⟨(45687/100000),(6549/10000),(973979/1000000),(172967/200000)⟩
  tangent := ⟨145444,38096,98768⟩
}
theorem cell2184_valid : cell2184.Valid where
  arc := arc015_valid
  norm := norm2184_valid
  time := time2184_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2185 : CellCertificate := {
  arc := arc016
  norm := norm2185
  time := time2185
  geometry := ⟨(23/50),(6549/10000),(973979/1000000),(172967/200000)⟩
  tangent := ⟨145444,38096,98768⟩
}
theorem cell2185_valid : cell2185.Valid where
  arc := arc016_valid
  norm := norm2185_valid
  time := time2185_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2186 : CellCertificate := {
  arc := arc017
  norm := norm2186
  time := time2186
  geometry := ⟨(93/200),(353981/500000),(48703/50000),(855871/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2186_valid : cell2186.Valid where
  arc := arc017_valid
  norm := norm2186_valid
  time := time2186_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2187 : CellCertificate := {
  arc := arc018
  norm := norm2187
  time := time2187
  geometry := ⟨(47/100),(353981/500000),(48703/50000),(855871/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2187_valid : cell2187.Valid where
  arc := arc018_valid
  norm := norm2187_valid
  time := time2187_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2188 : CellCertificate := {
  arc := arc019
  norm := norm2188
  time := time2188
  geometry := ⟨(19/40),(353981/500000),(48703/50000),(855871/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2188_valid : cell2188.Valid where
  arc := arc019_valid
  norm := norm2188_valid
  time := time2188_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2189 : CellCertificate := {
  arc := arc020
  norm := norm2189
  time := time2189
  geometry := ⟨(12/25),(353981/500000),(48703/50000),(855871/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2189_valid : cell2189.Valid where
  arc := arc020_valid
  norm := norm2189_valid
  time := time2189_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

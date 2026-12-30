module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch222
import all Strichartz.RadialEndpoint30NormBatch222
public import Strichartz.RadialAssembly30TimeBatch222
import all Strichartz.RadialAssembly30TimeBatch222

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2220 : CellCertificate := {
  arc := arc010
  norm := norm2220
  time := time2220
  geometry := ⟨(343/800),(654073/1000000),(487981/500000),(860617/1000000)⟩
  tangent := ⟨145267,38004,98849⟩
}
theorem cell2220_valid : cell2220.Valid where
  arc := arc010_valid
  norm := norm2220_valid
  time := time2220_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2221 : CellCertificate := {
  arc := arc011
  norm := norm2221
  time := time2221
  geometry := ⟨(87/200),(654073/1000000),(487981/500000),(860617/1000000)⟩
  tangent := ⟨145267,38004,98849⟩
}
theorem cell2221_valid : cell2221.Valid where
  arc := arc011_valid
  norm := norm2221_valid
  time := time2221_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2222 : CellCertificate := {
  arc := arc012
  norm := norm2222
  time := time2222
  geometry := ⟨(353/800),(654073/1000000),(487981/500000),(860617/1000000)⟩
  tangent := ⟨145267,38004,98849⟩
}
theorem cell2222_valid : cell2222.Valid where
  arc := arc012_valid
  norm := norm2222_valid
  time := time2222_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2223 : CellCertificate := {
  arc := arc013
  norm := norm2223
  time := time2223
  geometry := ⟨(179/400),(654073/1000000),(487981/500000),(860617/1000000)⟩
  tangent := ⟨145267,38004,98849⟩
}
theorem cell2223_valid : cell2223.Valid where
  arc := arc013_valid
  norm := norm2223_valid
  time := time2223_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2224 : CellCertificate := {
  arc := arc014
  norm := norm2224
  time := time2224
  geometry := ⟨(363/800),(654073/1000000),(487981/500000),(860617/1000000)⟩
  tangent := ⟨145267,38004,98849⟩
}
theorem cell2224_valid : cell2224.Valid where
  arc := arc014_valid
  norm := norm2224_valid
  time := time2224_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2225 : CellCertificate := {
  arc := arc015
  norm := norm2225
  time := time2225
  geometry := ⟨(45687/100000),(654073/1000000),(487981/500000),(860617/1000000)⟩
  tangent := ⟨145267,38004,98849⟩
}
theorem cell2225_valid : cell2225.Valid where
  arc := arc015_valid
  norm := norm2225_valid
  time := time2225_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2226 : CellCertificate := {
  arc := arc016
  norm := norm2226
  time := time2226
  geometry := ⟨(23/50),(654073/1000000),(487981/500000),(860617/1000000)⟩
  tangent := ⟨145267,38004,98849⟩
}
theorem cell2226_valid : cell2226.Valid where
  arc := arc016_valid
  norm := norm2226_valid
  time := time2226_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2227 : CellCertificate := {
  arc := arc017
  norm := norm2227
  time := time2227
  geometry := ⟨(93/200),(705071/1000000),(487917/500000),(851859/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell2227_valid : cell2227.Valid where
  arc := arc017_valid
  norm := norm2227_valid
  time := time2227_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2228 : CellCertificate := {
  arc := arc018
  norm := norm2228
  time := time2228
  geometry := ⟨(47/100),(705071/1000000),(487917/500000),(851859/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell2228_valid : cell2228.Valid where
  arc := arc018_valid
  norm := norm2228_valid
  time := time2228_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2229 : CellCertificate := {
  arc := arc019
  norm := norm2229
  time := time2229
  geometry := ⟨(19/40),(705071/1000000),(487917/500000),(851859/1000000)⟩
  tangent := ⟨146007,38388,98514⟩
}
theorem cell2229_valid : cell2229.Valid where
  arc := arc019_valid
  norm := norm2229_valid
  time := time2229_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

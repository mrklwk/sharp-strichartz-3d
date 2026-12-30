module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch021
import all Strichartz.RadialEndpoint30NormBatch021
public import Strichartz.RadialAssembly30TimeBatch021
import all Strichartz.RadialAssembly30TimeBatch021

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0210 : CellCertificate := {
  arc := arc017
  norm := norm0210
  time := time0210
  geometry := ⟨(1/2),(78869/125000),(959209/1000000),(214019/250000)⟩
  tangent := ⟨103625,18411,123138⟩
}
theorem cell0210_valid : cell0210.Valid where
  arc := arc017_valid
  norm := norm0210_valid
  time := time0210_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0211 : CellCertificate := {
  arc := arc027
  norm := norm0211
  time := time0211
  geometry := ⟨(11/20),(178403/250000),(60043/62500),(844251/1000000)⟩
  tangent := ⟨103641,18418,123125⟩
}
theorem cell0211_valid : cell0211.Valid where
  arc := arc027_valid
  norm := norm0211_valid
  time := time0211_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0212 : CellCertificate := {
  arc := arc069
  norm := norm0212
  time := time0212
  geometry := ⟨(3/5),(752113/1000000),(958609/1000000),(418709/500000)⟩
  tangent := ⟨103851,18504,122966⟩
}
theorem cell0212_valid : cell0212.Valid where
  arc := arc069_valid
  norm := norm0212_valid
  time := time0212_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0213 : CellCertificate := {
  arc := arc095
  norm := norm0213
  time := time0213
  geometry := ⟨(17/25),(785851/1000000),(38169/40000),(166431/200000)⟩
  tangent := ⟨103461,18344,123262⟩
}
theorem cell0213_valid : cell0213.Valid where
  arc := arc095_valid
  norm := norm0213_valid
  time := time0213_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0214 : CellCertificate := {
  arc := arc105
  norm := norm0214
  time := time0214
  geometry := ⟨(4/5),(835287/1000000),(945601/1000000),(829351/1000000)⟩
  tangent := ⟨103317,18285,123372⟩
}
theorem cell0214_valid : cell0214.Valid where
  arc := arc105_valid
  norm := norm0214_valid
  time := time0214_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0215 : CellCertificate := {
  arc := arc107
  norm := norm0215
  time := time0215
  geometry := ⟨1,(69/100),(3727/4000),(416591/500000)⟩
  tangent := ⟨103281,18270,123400⟩
}
theorem cell0215_valid : cell0215.Valid where
  arc := arc107_valid
  norm := norm0215_valid
  time := time0215_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0216 : CellCertificate := {
  arc := arc000
  norm := norm0216
  time := time0216
  geometry := ⟨(41/100),(586867/1000000),(812099/1000000),(863323/1000000)⟩
  tangent := ⟨103261,18262,123415⟩
}
theorem cell0216_valid : cell0216.Valid where
  arc := arc000_valid
  norm := norm0216_valid
  time := time0216_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0217 : CellCertificate := {
  arc := arc009
  norm := norm0217
  time := time0217
  geometry := ⟨(23/50),(556361/1000000),(472357/500000),(869983/1000000)⟩
  tangent := ⟨103989,18560,122864⟩
}
theorem cell0217_valid : cell0217.Valid where
  arc := arc009_valid
  norm := norm0217_valid
  time := time0217_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0218 : CellCertificate := {
  arc := arc017
  norm := norm0218
  time := time0218
  geometry := ⟨(1/2),(317929/500000),(191829/200000),(856423/1000000)⟩
  tangent := ⟨104569,18797,122435⟩
}
theorem cell0218_valid : cell0218.Valid where
  arc := arc017_valid
  norm := norm0218_valid
  time := time0218_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0219 : CellCertificate := {
  arc := arc027
  norm := norm0219
  time := time0219
  geometry := ⟨(11/20),(358179/500000),(19209/20000),(422503/500000)⟩
  tangent := ⟨104756,18874,122297⟩
}
theorem cell0219_valid : cell0219.Valid where
  arc := arc027_valid
  norm := norm0219_valid
  time := time0219_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch016
import all Strichartz.RadialEndpoint30NormBatch016
public import Strichartz.RadialAssembly30TimeBatch016
import all Strichartz.RadialAssembly30TimeBatch016

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0160 : CellCertificate := {
  arc := arc000
  norm := norm0160
  time := time0160
  geometry := ⟨(41/100),(289301/500000),(4351/5000),(840493/1000000)⟩
  tangent := ⟨101674,17621,124629⟩
}
theorem cell0160_valid : cell0160.Valid where
  arc := arc000_valid
  norm := norm0160_valid
  time := time0160_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0161 : CellCertificate := {
  arc := arc009
  norm := norm0161
  time := time0161
  geometry := ⟨(23/50),(558347/1000000),(883409/1000000),(862093/1000000)⟩
  tangent := ⟨103208,18240,123456⟩
}
theorem cell0161_valid : cell0161.Valid where
  arc := arc009_valid
  norm := norm0161_valid
  time := time0161_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0162 : CellCertificate := {
  arc := arc017
  norm := norm0162
  time := time0162
  geometry := ⟨(1/2),(29967/50000),(959373/1000000),(853941/1000000)⟩
  tangent := ⟨103128,18208,123515⟩
}
theorem cell0162_valid : cell0162.Valid where
  arc := arc017_valid
  norm := norm0162_valid
  time := time0162_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0163 : CellCertificate := {
  arc := arc027
  norm := norm0163
  time := time0163
  geometry := ⟨(11/20),(13913/20000),(962063/1000000),(420247/500000)⟩
  tangent := ⟨103242,18254,123430⟩
}
theorem cell0163_valid : cell0163.Valid where
  arc := arc027_valid
  norm := norm0163_valid
  time := time0163_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0164 : CellCertificate := {
  arc := arc069
  norm := norm0164
  time := time0164
  geometry := ⟨(3/5),(369753/500000),(120053/125000),(832937/1000000)⟩
  tangent := ⟨103264,18263,123413⟩
}
theorem cell0164_valid : cell0164.Valid where
  arc := arc069_valid
  norm := norm0164_valid
  time := time0164_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0165 : CellCertificate := {
  arc := arc095
  norm := norm0165
  time := time0165
  geometry := ⟨(17/25),(31027/40000),(478157/500000),(165441/200000)⟩
  tangent := ⟨103254,18259,123420⟩
}
theorem cell0165_valid : cell0165.Valid where
  arc := arc095_valid
  norm := norm0165_valid
  time := time0165_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0166 : CellCertificate := {
  arc := arc105
  norm := norm0166
  time := time0166
  geometry := ⟨(4/5),(827253/1000000),(948031/1000000),(823907/1000000)⟩
  tangent := ⟨103261,18262,123415⟩
}
theorem cell0166_valid : cell0166.Valid where
  arc := arc105_valid
  norm := norm0166_valid
  time := time0166_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0167 : CellCertificate := {
  arc := arc107
  norm := norm0167
  time := time0167
  geometry := ⟨1,(69/100),(934667/1000000),(206851/250000)⟩
  tangent := ⟨103259,18261,123417⟩
}
theorem cell0167_valid : cell0167.Valid where
  arc := arc107_valid
  norm := norm0167_valid
  time := time0167_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0168 : CellCertificate := {
  arc := arc000
  norm := norm0168
  time := time0168
  geometry := ⟨(41/100),(290113/500000),(434531/500000),(840917/1000000)⟩
  tangent := ⟨101691,17628,124616⟩
}
theorem cell0168_valid : cell0168.Valid where
  arc := arc000_valid
  norm := norm0168_valid
  time := time0168_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0169 : CellCertificate := {
  arc := arc009
  norm := norm0169
  time := time0169
  geometry := ⟨(23/50),(69659/125000),(890061/1000000),(34563/40000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0169_valid : cell0169.Valid where
  arc := arc009_valid
  norm := norm0169_valid
  time := time0169_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

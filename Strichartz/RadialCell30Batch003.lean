module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch003
import all Strichartz.RadialEndpoint30NormBatch003
public import Strichartz.RadialAssembly30TimeBatch003
import all Strichartz.RadialAssembly30TimeBatch003

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0030 : CellCertificate := {
  arc := arc105
  norm := norm0030
  time := time0030
  geometry := ⟨(4/5),(803059/1000000),(9543/10000),(810967/1000000)⟩
  tangent := ⟨97017,15800,128347⟩
}
theorem cell0030_valid : cell0030.Valid where
  arc := arc105_valid
  norm := norm0030_valid
  time := time0030_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0031 : CellCertificate := {
  arc := arc107
  norm := norm0031
  time := time0031
  geometry := ⟨1,(438551/500000),(117761/125000),(813677/1000000)⟩
  tangent := ⟨97066,15819,128306⟩
}
theorem cell0031_valid : cell0031.Valid where
  arc := arc107_valid
  norm := norm0031_valid
  time := time0031_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0032 : CellCertificate := {
  arc := arc000
  norm := norm0032
  time := time0032
  geometry := ⟨(41/100),(577617/1000000),(754217/1000000),(25817/31250)⟩
  tangent := ⟨267000,103628,64101⟩
}
theorem cell0032_valid : cell0032.Valid where
  arc := arc000_valid
  norm := norm0032_valid
  time := time0032_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0033 : CellCertificate := {
  arc := arc009
  norm := norm0033
  time := time0033
  geometry := ⟨(23/50),(21851/40000),(894261/1000000),(854537/1000000)⟩
  tangent := ⟨97022,15802,128343⟩
}
theorem cell0033_valid : cell0033.Valid where
  arc := arc009_valid
  norm := norm0033_valid
  time := time0033_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0034 : CellCertificate := {
  arc := arc017
  norm := norm0034
  time := time0034
  geometry := ⟨(1/2),(509389/1000000),(956313/1000000),(850603/1000000)⟩
  tangent := ⟨97016,15800,128347⟩
}
theorem cell0034_valid : cell0034.Valid where
  arc := arc017_valid
  norm := norm0034_valid
  time := time0034_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0035 : CellCertificate := {
  arc := arc027
  norm := norm0035
  time := time0035
  geometry := ⟨(11/20),(160207/250000),(241169/250000),(166831/200000)⟩
  tangent := ⟨97027,15804,128338⟩
}
theorem cell0035_valid : cell0035.Valid where
  arc := arc027_valid
  norm := norm0035_valid
  time := time0035_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0036 : CellCertificate := {
  arc := arc069
  norm := norm0036
  time := time0036
  geometry := ⟨(3/5),(351881/500000),(482313/500000),(823481/1000000)⟩
  tangent := ⟨97043,15810,128326⟩
}
theorem cell0036_valid : cell0036.Valid where
  arc := arc069_valid
  norm := norm0036_valid
  time := time0036_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0037 : CellCertificate := {
  arc := arc095
  norm := norm0037
  time := time0037
  geometry := ⟨(17/25),(14951/20000),(961309/1000000),(816381/1000000)⟩
  tangent := ⟨97064,15818,128308⟩
}
theorem cell0037_valid : cell0037.Valid where
  arc := arc095_valid
  norm := norm0037_valid
  time := time0037_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0038 : CellCertificate := {
  arc := arc105
  norm := norm0038
  time := time0038
  geometry := ⟨(4/5),(805191/1000000),(476961/500000),(811839/1000000)⟩
  tangent := ⟨97108,15835,128271⟩
}
theorem cell0038_valid : cell0038.Valid where
  arc := arc105_valid
  norm := norm0038_valid
  time := time0038_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0039 : CellCertificate := {
  arc := arc107
  norm := norm0039
  time := time0039
  geometry := ⟨1,(878153/1000000),(941637/1000000),(407221/500000)⟩
  tangent := ⟨98533,16384,127107⟩
}
theorem cell0039_valid : cell0039.Valid where
  arc := arc107_valid
  norm := norm0039_valid
  time := time0039_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

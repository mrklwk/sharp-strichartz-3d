module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch026
import all Strichartz.RadialEndpoint30NormBatch026
public import Strichartz.RadialAssembly30TimeBatch026
import all Strichartz.RadialAssembly30TimeBatch026

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0260 : CellCertificate := {
  arc := arc039
  norm := norm0260
  time := time0260
  geometry := ⟨(11/20),(362701/500000),(240067/250000),(424499/500000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0260_valid : cell0260.Valid where
  arc := arc039_valid
  norm := norm0260_valid
  time := time0260_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0261 : CellCertificate := {
  arc := arc069
  norm := norm0261
  time := time0261
  geometry := ⟨(23/40),(190097/250000),(958019/1000000),(842573/1000000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0261_valid : cell0261.Valid where
  arc := arc069_valid
  norm := norm0261_valid
  time := time0261_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0262 : CellCertificate := {
  arc := arc087
  norm := norm0262
  time := time0262
  geometry := ⟨(3/5),(190097/250000),(958019/1000000),(842573/1000000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0262_valid : cell0262.Valid where
  arc := arc087_valid
  norm := norm0262_valid
  time := time0262_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0263 : CellCertificate := {
  arc := arc095
  norm := norm0263
  time := time0263
  geometry := ⟨(16/25),(792937/1000000),(119189/125000),(837753/1000000)⟩
  tangent := ⟨103265,18263,123414⟩
}
theorem cell0263_valid : cell0263.Valid where
  arc := arc095_valid
  norm := norm0263_valid
  time := time0263_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0264 : CellCertificate := {
  arc := arc102
  norm := norm0264
  time := time0264
  geometry := ⟨(17/25),(792937/1000000),(119189/125000),(837753/1000000)⟩
  tangent := ⟨103265,18263,123414⟩
}
theorem cell0264_valid : cell0264.Valid where
  arc := arc102_valid
  norm := norm0264_valid
  time := time0264_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0265 : CellCertificate := {
  arc := arc105
  norm := norm0265
  time := time0265
  geometry := ⟨(4/5),(840949/1000000),(118093/125000),(835289/1000000)⟩
  tangent := ⟨103264,18263,123413⟩
}
theorem cell0265_valid : cell0265.Valid where
  arc := arc105_valid
  norm := norm0265_valid
  time := time0265_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0266 : CellCertificate := {
  arc := arc107
  norm := norm0266
  time := time0266
  geometry := ⟨1,(69/100),(465383/500000),(167883/200000)⟩
  tangent := ⟨101677,17623,124625⟩
}
theorem cell0266_valid : cell0266.Valid where
  arc := arc107_valid
  norm := norm0266_valid
  time := time0266_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0267 : CellCertificate := {
  arc := arc000
  norm := norm0267
  time := time0267
  geometry := ⟨(41/100),(296111/500000),(908279/1000000),(865007/1000000)⟩
  tangent := ⟨104870,18920,122215⟩
}
theorem cell0267_valid : cell0267.Valid where
  arc := arc000_valid
  norm := norm0267_valid
  time := time0267_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0268 : CellCertificate := {
  arc := arc009
  norm := norm0268
  time := time0268
  geometry := ⟨(23/50),(556851/1000000),(237/250),(875891/1000000)⟩
  tangent := ⟨104869,18920,122215⟩
}
theorem cell0268_valid : cell0268.Valid where
  arc := arc009_valid
  norm := norm0268_valid
  time := time0268_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0269 : CellCertificate := {
  arc := arc017
  norm := norm0269
  time := time0269
  geometry := ⟨(12/25),(327993/500000),(959479/1000000),(430053/500000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0269_valid : cell0269.Valid where
  arc := arc017_valid
  norm := norm0269_valid
  time := time0269_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch025
import all Strichartz.RadialEndpoint30NormBatch025
public import Strichartz.RadialAssembly30TimeBatch025
import all Strichartz.RadialAssembly30TimeBatch025

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0250 : CellCertificate := {
  arc := arc017
  norm := norm0250
  time := time0250
  geometry := ⟨(1/2),(325253/500000),(119917/125000),(42933/50000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0250_valid : cell0250.Valid where
  arc := arc017_valid
  norm := norm0250_valid
  time := time0250_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0251 : CellCertificate := {
  arc := arc027
  norm := norm0251
  time := time0251
  geometry := ⟨(11/20),(180959/250000),(480141/500000),(848201/1000000)⟩
  tangent := ⟨103269,18265,123409⟩
}
theorem cell0251_valid : cell0251.Valid where
  arc := arc027_valid
  norm := norm0251_valid
  time := time0251_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0252 : CellCertificate := {
  arc := arc069
  norm := norm0252
  time := time0252
  geometry := ⟨(3/5),(94897/125000),(479019/500000),(841733/1000000)⟩
  tangent := ⟨103269,18265,123409⟩
}
theorem cell0252_valid : cell0252.Valid where
  arc := arc069_valid
  norm := norm0252_valid
  time := time0252_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0253 : CellCertificate := {
  arc := arc095
  norm := norm0253
  time := time0253
  geometry := ⟨(17/25),(791753/1000000),(953603/1000000),(836761/1000000)⟩
  tangent := ⟨103263,18262,123416⟩
}
theorem cell0253_valid : cell0253.Valid where
  arc := arc095_valid
  norm := norm0253_valid
  time := time0253_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0254 : CellCertificate := {
  arc := arc105
  norm := norm0254
  time := time0254
  geometry := ⟨(4/5),(168061/200000),(47243/50000),(834271/1000000)⟩
  tangent := ⟨103264,18263,123413⟩
}
theorem cell0254_valid : cell0254.Valid where
  arc := arc105_valid
  norm := norm0254_valid
  time := time0254_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0255 : CellCertificate := {
  arc := arc107
  norm := norm0255
  time := time0255
  geometry := ⟨1,(69/100),(232727/250000),(419169/500000)⟩
  tangent := ⟨101678,17623,124625⟩
}
theorem cell0255_valid : cell0255.Valid where
  arc := arc107_valid
  norm := norm0255_valid
  time := time0255_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0256 : CellCertificate := {
  arc := arc000
  norm := norm0256
  time := time0256
  geometry := ⟨(41/100),(296191/500000),(411281/500000),(434893/500000)⟩
  tangent := ⟨104810,18896,122258⟩
}
theorem cell0256_valid : cell0256.Valid where
  arc := arc000_valid
  norm := norm0256_valid
  time := time0256_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0257 : CellCertificate := {
  arc := arc009
  norm := norm0257
  time := time0257
  geometry := ⟨(23/50),(6959/12500),(947393/1000000),(874983/1000000)⟩
  tangent := ⟨104854,18914,122225⟩
}
theorem cell0257_valid : cell0257.Valid where
  arc := arc009_valid
  norm := norm0257_valid
  time := time0257_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0258 : CellCertificate := {
  arc := arc017
  norm := norm0258
  time := time0258
  geometry := ⟨(1/2),(326761/500000),(191883/200000),(859441/1000000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0258_valid : cell0258.Valid where
  arc := arc017_valid
  norm := norm0258_valid
  time := time0258_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0259 : CellCertificate := {
  arc := arc027
  norm := norm0259
  time := time0259
  geometry := ⟨(21/40),(362701/500000),(240067/250000),(424499/500000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0259_valid : cell0259.Valid where
  arc := arc027_valid
  norm := norm0259_valid
  time := time0259_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

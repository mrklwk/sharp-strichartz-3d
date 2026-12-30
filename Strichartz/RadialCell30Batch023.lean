module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch023
import all Strichartz.RadialEndpoint30NormBatch023
public import Strichartz.RadialAssembly30TimeBatch023
import all Strichartz.RadialAssembly30TimeBatch023

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0230 : CellCertificate := {
  arc := arc105
  norm := norm0230
  time := time0230
  geometry := ⟨(4/5),(837339/1000000),(472607/500000),(831299/1000000)⟩
  tangent := ⟨103269,18265,123409⟩
}
theorem cell0230_valid : cell0230.Valid where
  arc := arc105_valid
  norm := norm0230_valid
  time := time0230_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0231 : CellCertificate := {
  arc := arc107
  norm := norm0231
  time := time0231
  geometry := ⟨1,(69/100),(7451/8000),(835161/1000000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0231_valid : cell0231.Valid where
  arc := arc107_valid
  norm := norm0231_valid
  time := time0231_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0232 : CellCertificate := {
  arc := arc000
  norm := norm0232
  time := time0232
  geometry := ⟨(41/100),(23559/40000),(818739/1000000),(108257/125000)⟩
  tangent := ⟨104221,18655,122691⟩
}
theorem cell0232_valid : cell0232.Valid where
  arc := arc000_valid
  norm := norm0232_valid
  time := time0232_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0233 : CellCertificate := {
  arc := arc009
  norm := norm0233
  time := time0233
  geometry := ⟨(23/50),(27819/50000),(118233/125000),(872103/1000000)⟩
  tangent := ⟨104877,18923,122210⟩
}
theorem cell0233_valid : cell0233.Valid where
  arc := arc009_valid
  norm := norm0233_valid
  time := time0233_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0234 : CellCertificate := {
  arc := arc017
  norm := norm0234
  time := time0234
  geometry := ⟨(1/2),(20111/31250),(95917/100000),(85763/100000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0234_valid : cell0234.Valid where
  arc := arc017_valid
  norm := norm0234_valid
  time := time0234_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0235 : CellCertificate := {
  arc := arc027
  norm := norm0235
  time := time0235
  geometry := ⟨(11/20),(7201/10000),(60021/62500),(423259/500000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0235_valid : cell0235.Valid where
  arc := arc027_valid
  norm := norm0235_valid
  time := time0235_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0236 : CellCertificate := {
  arc := arc069
  norm := norm0236
  time := time0236
  geometry := ⟨(3/5),(756479/1000000),(119777/125000),(839743/1000000)⟩
  tangent := ⟨103274,18267,123406⟩
}
theorem cell0236_valid : cell0236.Valid where
  arc := arc069_valid
  norm := norm0236_valid
  time := time0236_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0237 : CellCertificate := {
  arc := arc095
  norm := norm0237
  time := time0237
  geometry := ⟨(17/25),(157919/200000),(476869/500000),(417441/500000)⟩
  tangent := ⟨103262,18262,123415⟩
}
theorem cell0237_valid : cell0237.Valid where
  arc := arc095_valid
  norm := norm0237_valid
  time := time0237_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0238 : CellCertificate := {
  arc := arc105
  norm := norm0238
  time := time0238
  geometry := ⟨(4/5),(167661/200000),(472543/500000),(26009/31250)⟩
  tangent := ⟨103269,18265,123409⟩
}
theorem cell0238_valid : cell0238.Valid where
  arc := arc105_valid
  norm := norm0238_valid
  time := time0238_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0239 : CellCertificate := {
  arc := arc107
  norm := norm0239
  time := time0239
  geometry := ⟨1,(69/100),(465613/500000),(836231/1000000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0239_valid : cell0239.Valid where
  arc := arc107_valid
  norm := norm0239_valid
  time := time0239_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

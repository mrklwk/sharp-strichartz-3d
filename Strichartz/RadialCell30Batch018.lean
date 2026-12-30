module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch018
import all Strichartz.RadialEndpoint30NormBatch018
public import Strichartz.RadialAssembly30TimeBatch018
import all Strichartz.RadialAssembly30TimeBatch018

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0180 : CellCertificate := {
  arc := arc069
  norm := norm0180
  time := time0180
  geometry := ⟨(3/5),(743897/1000000),(239953/250000),(417109/500000)⟩
  tangent := ⟨103262,18262,123415⟩
}
theorem cell0180_valid : cell0180.Valid where
  arc := arc069_valid
  norm := norm0180_valid
  time := time0180_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0181 : CellCertificate := {
  arc := arc095
  norm := norm0181
  time := time0181
  geometry := ⟨(17/25),(194771/250000),(59727/62500),(51799/62500)⟩
  tangent := ⟨103273,18266,123408⟩
}
theorem cell0181_valid : cell0181.Valid where
  arc := arc095_valid
  norm := norm0181_valid
  time := time0181_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0182 : CellCertificate := {
  arc := arc105
  norm := norm0182
  time := time0182
  geometry := ⟨(4/5),(103747/125000),(947233/1000000),(82567/100000)⟩
  tangent := ⟨103265,18263,123414⟩
}
theorem cell0182_valid : cell0182.Valid where
  arc := arc105_valid
  norm := norm0182_valid
  time := time0182_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0183 : CellCertificate := {
  arc := arc107
  norm := norm0183
  time := time0183
  geometry := ⟨1,(69/100),(466833/500000),(414613/500000)⟩
  tangent := ⟨103226,18248,123441⟩
}
theorem cell0183_valid : cell0183.Valid where
  arc := arc107_valid
  norm := norm0183_valid
  time := time0183_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0184 : CellCertificate := {
  arc := arc000
  norm := norm0184
  time := time0184
  geometry := ⟨(41/100),(291299/500000),(807287/1000000),(107347/125000)⟩
  tangent := ⟨101924,17723,124431⟩
}
theorem cell0184_valid : cell0184.Valid where
  arc := arc000_valid
  norm := norm0184_valid
  time := time0184_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0185 : CellCertificate := {
  arc := arc009
  norm := norm0185
  time := time0185
  geometry := ⟨(23/50),(278519/500000),(471211/500000),(433317/500000)⟩
  tangent := ⟨103270,18265,123410⟩
}
theorem cell0185_valid : cell0185.Valid where
  arc := arc009_valid
  norm := norm0185_valid
  time := time0185_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0186 : CellCertificate := {
  arc := arc017
  norm := norm0186
  time := time0186
  geometry := ⟨(1/2),(307829/500000),(191869/200000),(855033/1000000)⟩
  tangent := ⟨103270,18265,123410⟩
}
theorem cell0186_valid : cell0186.Valid where
  arc := arc017_valid
  norm := norm0186_valid
  time := time0186_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0187 : CellCertificate := {
  arc := arc027
  norm := norm0187
  time := time0187
  geometry := ⟨(11/20),(3523/5000),(48071/50000),(84233/100000)⟩
  tangent := ⟨103262,18262,123415⟩
}
theorem cell0187_valid : cell0187.Valid where
  arc := arc027_valid
  norm := norm0187_valid
  time := time0187_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0188 : CellCertificate := {
  arc := arc069
  norm := norm0188
  time := time0188
  geometry := ⟨(3/5),(745871/1000000),(191907/200000),(13048/15625)⟩
  tangent := ⟨103273,18266,123408⟩
}
theorem cell0188_valid : cell0188.Valid where
  arc := arc069_valid
  norm := norm0188_valid
  time := time0188_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0189 : CellCertificate := {
  arc := arc095
  norm := norm0189
  time := time0189
  geometry := ⟨(17/25),(780831/1000000),(191061/200000),(82957/100000)⟩
  tangent := ⟨103264,18263,123413⟩
}
theorem cell0189_valid : cell0189.Valid where
  arc := arc095_valid
  norm := norm0189_valid
  time := time0189_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

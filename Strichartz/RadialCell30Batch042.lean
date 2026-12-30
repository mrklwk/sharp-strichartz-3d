module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch042
import all Strichartz.RadialEndpoint30NormBatch042
public import Strichartz.RadialAssembly30TimeBatch042
import all Strichartz.RadialAssembly30TimeBatch042

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0420 : CellCertificate := {
  arc := arc106
  norm := norm0420
  time := time0420
  geometry := ⟨(4/5),(168841/200000),(944453/1000000),(1679/2000)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0420_valid : cell0420.Valid where
  arc := arc106_valid
  norm := norm0420_valid
  time := time0420_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0421 : CellCertificate := {
  arc := arc107
  norm := norm0421
  time := time0421
  geometry := ⟨1,(69/100),(465189/500000),(843763/1000000)⟩
  tangent := ⟨103271,18266,123407⟩
}
theorem cell0421_valid : cell0421.Valid where
  arc := arc107_valid
  norm := norm0421_valid
  time := time0421_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0422 : CellCertificate := {
  arc := arc000
  norm := norm0422
  time := time0422
  geometry := ⟨(41/100),(579749/1000000),(28477/31250),(866731/1000000)⟩
  tangent := ⟨104878,18924,122207⟩
}
theorem cell0422_valid : cell0422.Valid where
  arc := arc000_valid
  norm := norm0422_valid
  time := time0422_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0423 : CellCertificate := {
  arc := arc009
  norm := norm0423
  time := time0423
  geometry := ⟨(87/200),(548241/1000000),(477199/500000),(218153/250000)⟩
  tangent := ⟨103289,18273,123395⟩
}
theorem cell0423_valid : cell0423.Valid where
  arc := arc009_valid
  norm := norm0423_valid
  time := time0423_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0424 : CellCertificate := {
  arc := arc012
  norm := norm0424
  time := time0424
  geometry := ⟨(179/400),(548241/1000000),(477199/500000),(218153/250000)⟩
  tangent := ⟨103289,18273,123395⟩
}
theorem cell0424_valid : cell0424.Valid where
  arc := arc012_valid
  norm := norm0424_valid
  time := time0424_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0425 : CellCertificate := {
  arc := arc014
  norm := norm0425
  time := time0425
  geometry := ⟨(23/50),(548241/1000000),(477199/500000),(218153/250000)⟩
  tangent := ⟨103289,18273,123395⟩
}
theorem cell0425_valid : cell0425.Valid where
  arc := arc014_valid
  norm := norm0425_valid
  time := time0425_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0426 : CellCertificate := {
  arc := arc017
  norm := norm0426
  time := time0426
  geometry := ⟨(47/100),(333443/500000),(959819/1000000),(10789/12500)⟩
  tangent := ⟨107649,20082,120197⟩
}
theorem cell0426_valid : cell0426.Valid where
  arc := arc017_valid
  norm := norm0426_valid
  time := time0426_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0427 : CellCertificate := {
  arc := arc019
  norm := norm0427
  time := time0427
  geometry := ⟨(12/25),(333443/500000),(959819/1000000),(10789/12500)⟩
  tangent := ⟨107649,20082,120197⟩
}
theorem cell0427_valid : cell0427.Valid where
  arc := arc019_valid
  norm := norm0427_valid
  time := time0427_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0428 : CellCertificate := {
  arc := arc021
  norm := norm0428
  time := time0428
  geometry := ⟨(97/200),(333443/500000),(959819/1000000),(10789/12500)⟩
  tangent := ⟨107649,20082,120197⟩
}
theorem cell0428_valid : cell0428.Valid where
  arc := arc021_valid
  norm := norm0428_valid
  time := time0428_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0429 : CellCertificate := {
  arc := arc022
  norm := norm0429
  time := time0429
  geometry := ⟨(49/100),(333443/500000),(959819/1000000),(10789/12500)⟩
  tangent := ⟨107649,20082,120197⟩
}
theorem cell0429_valid : cell0429.Valid where
  arc := arc022_valid
  norm := norm0429_valid
  time := time0429_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

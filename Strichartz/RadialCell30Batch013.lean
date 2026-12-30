module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch013
import all Strichartz.RadialEndpoint30NormBatch013
public import Strichartz.RadialAssembly30TimeBatch013
import all Strichartz.RadialAssembly30TimeBatch013

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0130 : CellCertificate := {
  arc := arc017
  norm := norm0130
  time := time0130
  geometry := ⟨(1/2),(289183/500000),(479593/500000),(853361/1000000)⟩
  tangent := ⟨101683,17625,124621⟩
}
theorem cell0130_valid : cell0130.Valid where
  arc := arc017_valid
  norm := norm0130_valid
  time := time0130_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0131 : CellCertificate := {
  arc := arc027
  norm := norm0131
  time := time0131
  geometry := ⟨(11/20),(68359/100000),(30087/31250),(8387/10000)⟩
  tangent := ⟨101685,17626,124619⟩
}
theorem cell0131_valid : cell0131.Valid where
  arc := arc027_valid
  norm := norm0131_valid
  time := time0131_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0132 : CellCertificate := {
  arc := arc069
  norm := norm0132
  time := time0132
  geometry := ⟨(3/5),(732137/1000000),(480701/500000),(830497/1000000)⟩
  tangent := ⟨101679,17623,124625⟩
}
theorem cell0132_valid : cell0132.Valid where
  arc := arc069_valid
  norm := norm0132_valid
  time := time0132_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0133 : CellCertificate := {
  arc := arc095
  norm := norm0133
  time := time0133
  geometry := ⟨(17/25),(153879/200000),(191497/200000),(16489/20000)⟩
  tangent := ⟨101674,17621,124629⟩
}
theorem cell0133_valid : cell0133.Valid where
  arc := arc095_valid
  norm := norm0133_valid
  time := time0133_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0134 : CellCertificate := {
  arc := arc105
  norm := norm0134
  time := time0134
  geometry := ⟨(4/5),(411083/500000),(949417/1000000),(820911/1000000)⟩
  tangent := ⟨101682,17625,124621⟩
}
theorem cell0134_valid : cell0134.Valid where
  arc := arc105_valid
  norm := norm0134_valid
  time := time0134_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0135 : CellCertificate := {
  arc := arc107
  norm := norm0135
  time := time0135
  geometry := ⟨1,(173151/250000),(468129/500000),(206039/250000)⟩
  tangent := ⟨101676,17622,124627⟩
}
theorem cell0135_valid : cell0135.Valid where
  arc := arc107_valid
  norm := norm0135_valid
  time := time0135_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0136 : CellCertificate := {
  arc := arc000
  norm := norm0136
  time := time0136
  geometry := ⟨(41/100),(577671/1000000),(750009/1000000),(818381/1000000)⟩
  tangent := ⟨118544,24881,112989⟩
}
theorem cell0136_valid : cell0136.Valid where
  arc := arc000_valid
  norm := norm0136_valid
  time := time0136_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0137 : CellCertificate := {
  arc := arc009
  norm := norm0137
  time := time0137
  geometry := ⟨(23/50),(139983/250000),(219999/250000),(13427/15625)⟩
  tangent := ⟨101677,17623,124625⟩
}
theorem cell0137_valid : cell0137.Valid where
  arc := arc009_valid
  norm := norm0137_valid
  time := time0137_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0138 : CellCertificate := {
  arc := arc017
  norm := norm0138
  time := time0138
  geometry := ⟨(1/2),(292299/500000),(959211/1000000),(106721/125000)⟩
  tangent := ⟨101675,17622,124627⟩
}
theorem cell0138_valid : cell0138.Valid where
  arc := arc017_valid
  norm := norm0138_valid
  time := time0138_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0139 : CellCertificate := {
  arc := arc027
  norm := norm0139
  time := time0139
  geometry := ⟨(11/20),(343241/500000),(962621/1000000),(419673/500000)⟩
  tangent := ⟨101720,17640,124592⟩
}
theorem cell0139_valid : cell0139.Valid where
  arc := arc027_valid
  norm := norm0139_valid
  time := time0139_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

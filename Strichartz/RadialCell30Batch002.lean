module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch002
import all Strichartz.RadialEndpoint30NormBatch002
public import Strichartz.RadialAssembly30TimeBatch002
import all Strichartz.RadialAssembly30TimeBatch002

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0020 : CellCertificate := {
  arc := arc069
  norm := norm0020
  time := time0020
  geometry := ⟨(3/5),(699481/1000000),(482567/500000),(41129/50000)⟩
  tangent := ⟨97021,15801,128346⟩
}
theorem cell0020_valid : cell0020.Valid where
  arc := arc069_valid
  norm := norm0020_valid
  time := time0020_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0021 : CellCertificate := {
  arc := arc095
  norm := norm0021
  time := time0021
  geometry := ⟨(17/25),(14879/20000),(240489/250000),(1019/1250)⟩
  tangent := ⟨97055,15815,128314⟩
}
theorem cell0021_valid : cell0021.Valid where
  arc := arc095_valid
  norm := norm0021_valid
  time := time0021_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0022 : CellCertificate := {
  arc := arc105
  norm := norm0022
  time := time0022
  geometry := ⟨(4/5),(802241/1000000),(954651/1000000),(202617/250000)⟩
  tangent := ⟨97020,15801,128345⟩
}
theorem cell0022_valid : cell0022.Valid where
  arc := arc105_valid
  norm := norm0022_valid
  time := time0022_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0023 : CellCertificate := {
  arc := arc107
  norm := norm0023
  time := time0023
  geometry := ⟨1,(175173/200000),(942523/1000000),(812921/1000000)⟩
  tangent := ⟨98438,16347,127184⟩
}
theorem cell0023_valid : cell0023.Valid where
  arc := arc107_valid
  norm := norm0023_valid
  time := time0023_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0024 : CellCertificate := {
  arc := arc000
  norm := norm0024
  time := time0024
  geometry := ⟨(41/100),(115527/200000),(757347/1000000),(206559/250000)⟩
  tangent := ⟨267000,103628,64101⟩
}
theorem cell0024_valid : cell0024.Valid where
  arc := arc000_valid
  norm := norm0024_valid
  time := time0024_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0025 : CellCertificate := {
  arc := arc009
  norm := norm0025
  time := time0025
  geometry := ⟨(23/50),(546833/1000000),(896301/1000000),(21359/25000)⟩
  tangent := ⟨95583,15257,129544⟩
}
theorem cell0025_valid : cell0025.Valid where
  arc := arc009_valid
  norm := norm0025_valid
  time := time0025_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0026 : CellCertificate := {
  arc := arc017
  norm := norm0026
  time := time0026
  geometry := ⟨(1/2),(253947/500000),(955877/1000000),(85031/100000)⟩
  tangent := ⟨95503,15227,129611⟩
}
theorem cell0026_valid : cell0026.Valid where
  arc := arc017_valid
  norm := norm0026_valid
  time := time0026_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0027 : CellCertificate := {
  arc := arc027
  norm := norm0027
  time := time0027
  geometry := ⟨(11/20),(318623/500000),(192963/200000),(833913/1000000)⟩
  tangent := ⟨96969,15782,128386⟩
}
theorem cell0027_valid : cell0027.Valid where
  arc := arc027_valid
  norm := norm0027_valid
  time := time0027_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0028 : CellCertificate := {
  arc := arc069
  norm := norm0028
  time := time0028
  geometry := ⟨(3/5),(701109/1000000),(964877/1000000),(822931/1000000)⟩
  tangent := ⟨97046,15811,128324⟩
}
theorem cell0028_valid : cell0028.Valid where
  arc := arc069_valid
  norm := norm0028_valid
  time := time0028_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0029 : CellCertificate := {
  arc := arc095
  norm := norm0029
  time := time0029
  geometry := ⟨(17/25),(186371/250000),(480831/500000),(815847/1000000)⟩
  tangent := ⟨97026,15803,128341⟩
}
theorem cell0029_valid : cell0029.Valid where
  arc := arc095_valid
  norm := norm0029_valid
  time := time0029_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

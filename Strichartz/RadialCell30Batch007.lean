module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch007
import all Strichartz.RadialEndpoint30NormBatch007
public import Strichartz.RadialAssembly30TimeBatch007
import all Strichartz.RadialAssembly30TimeBatch007

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0070 : CellCertificate := {
  arc := arc105
  norm := norm0070
  time := time0070
  geometry := ⟨(4/5),(405483/500000),(38097/40000),(25459/31250)⟩
  tangent := ⟨99265,16670,126516⟩
}
theorem cell0070_valid : cell0070.Valid where
  arc := arc105_valid
  norm := norm0070_valid
  time := time0070_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0071 : CellCertificate := {
  arc := arc107
  norm := norm0071
  time := time0071
  geometry := ⟨1,(440229/500000),(939869/1000000),(817451/1000000)⟩
  tangent := ⟨100107,16999,125851⟩
}
theorem cell0071_valid : cell0071.Valid where
  arc := arc107_valid
  norm := norm0071_valid
  time := time0071_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0072 : CellCertificate := {
  arc := arc000
  norm := norm0072
  time := time0072
  geometry := ⟨(41/100),(577639/1000000),(3/4),(165021/200000)⟩
  tangent := ⟨267000,103628,64101⟩
}
theorem cell0072_valid : cell0072.Valid where
  arc := arc000_valid
  norm := norm0072_valid
  time := time0072_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0073 : CellCertificate := {
  arc := arc009
  norm := norm0073
  time := time0073
  geometry := ⟨(23/50),(17679/31250),(915233/1000000),(848083/1000000)⟩
  tangent := ⟨98557,16393,127089⟩
}
theorem cell0073_valid : cell0073.Valid where
  arc := arc009_valid
  norm := norm0073_valid
  time := time0073_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0074 : CellCertificate := {
  arc := arc017
  norm := norm0074
  time := time0074
  geometry := ⟨(1/2),(530873/1000000),(958043/1000000),(852529/1000000)⟩
  tangent := ⟨98595,16408,127057⟩
}
theorem cell0074_valid : cell0074.Valid where
  arc := arc017_valid
  norm := norm0074_valid
  time := time0074_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0075 : CellCertificate := {
  arc := arc027
  norm := norm0075
  time := time0075
  geometry := ⟨(11/20),(329687/500000),(30121/31250),(10443/12500)⟩
  tangent := ⟨100079,16988,125873⟩
}
theorem cell0075_valid : cell0075.Valid where
  arc := arc027_valid
  norm := norm0075_valid
  time := time0075_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0076 : CellCertificate := {
  arc := arc069
  norm := norm0076
  time := time0076
  geometry := ⟨(3/5),(716011/1000000),(15051/15625),(10327/12500)⟩
  tangent := ⟨100011,16962,125925⟩
}
theorem cell0076_valid : cell0076.Valid where
  arc := arc069_valid
  norm := norm0076_valid
  time := time0076_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0077 : CellCertificate := {
  arc := arc095
  norm := norm0077
  time := time0077
  geometry := ⟨(17/25),(756601/1000000),(959711/1000000),(51219/62500)⟩
  tangent := ⟨100040,16973,125903⟩
}
theorem cell0077_valid : cell0077.Valid where
  arc := arc095_valid
  norm := norm0077_valid
  time := time0077_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0078 : CellCertificate := {
  arc := arc105
  norm := norm0078
  time := time0078
  geometry := ⟨(4/5),(812249/1000000),(476021/500000),(81541/100000)⟩
  tangent := ⟨100109,17000,125849⟩
}
theorem cell0078_valid : cell0078.Valid where
  arc := arc105_valid
  norm := norm0078_valid
  time := time0078_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0079 : CellCertificate := {
  arc := arc107
  norm := norm0079
  time := time0079
  geometry := ⟨1,(883963/1000000),(234859/250000),(163663/200000)⟩
  tangent := ⟨100106,16999,125851⟩
}
theorem cell0079_valid : cell0079.Valid where
  arc := arc107_valid
  norm := norm0079_valid
  time := time0079_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch005
import all Strichartz.RadialEndpoint30NormBatch005
public import Strichartz.RadialAssembly30TimeBatch005
import all Strichartz.RadialAssembly30TimeBatch005

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0050 : CellCertificate := {
  arc := arc017
  norm := norm0050
  time := time0050
  geometry := ⟨(1/2),(257537/500000),(478573/500000),(425811/500000)⟩
  tangent := ⟨97423,15957,128007⟩
}
theorem cell0050_valid : cell0050.Valid where
  arc := arc017_valid
  norm := norm0050_valid
  time := time0050_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0051 : CellCertificate := {
  arc := arc027
  norm := norm0051
  time := time0051
  geometry := ⟨(11/20),(647957/1000000),(30137/31250),(208677/250000)⟩
  tangent := ⟨98503,16372,127132⟩
}
theorem cell0051_valid : cell0051.Valid where
  arc := arc027_valid
  norm := norm0051_valid
  time := time0051_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0052 : CellCertificate := {
  arc := arc069
  norm := norm0052
  time := time0052
  geometry := ⟨(3/5),(177121/250000),(964079/1000000),(824601/1000000)⟩
  tangent := ⟨98554,16392,127090⟩
}
theorem cell0052_valid : cell0052.Valid where
  arc := arc069_valid
  norm := norm0052_valid
  time := time0052_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0053 : CellCertificate := {
  arc := arc095
  norm := norm0053
  time := time0053
  geometry := ⟨(17/25),(375589/500000),(960681/1000000),(817617/1000000)⟩
  tangent := ⟨98551,16390,127096⟩
}
theorem cell0053_valid : cell0053.Valid where
  arc := arc095_valid
  norm := norm0053_valid
  time := time0053_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0054 : CellCertificate := {
  arc := arc105
  norm := norm0054
  time := time0054
  geometry := ⟨(4/5),(202041/250000),(238293/250000),(81327/100000)⟩
  tangent := ⟨98537,16385,127105⟩
}
theorem cell0054_valid : cell0054.Valid where
  arc := arc105_valid
  norm := norm0054_valid
  time := time0054_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0055 : CellCertificate := {
  arc := arc107
  norm := norm0055
  time := time0055
  geometry := ⟨1,(878933/1000000),(470377/500000),(815877/1000000)⟩
  tangent := ⟨98584,16403,127068⟩
}
theorem cell0055_valid : cell0055.Valid where
  arc := arc107_valid
  norm := norm0055_valid
  time := time0055_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0056 : CellCertificate := {
  arc := arc000
  norm := norm0056
  time := time0056
  geometry := ⟨(41/100),(115527/200000),(767129/1000000),(51653/62500)⟩
  tangent := ⟨267000,103628,64101⟩
}
theorem cell0056_valid : cell0056.Valid where
  arc := arc000_valid
  norm := norm0056_valid
  time := time0056_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0057 : CellCertificate := {
  arc := arc009
  norm := norm0057
  time := time0057
  geometry := ⟨(23/50),(11333/20000),(437353/500000),(106267/125000)⟩
  tangent := ⟨98555,16392,127091⟩
}
theorem cell0057_valid : cell0057.Valid where
  arc := arc009_valid
  norm := norm0057_valid
  time := time0057_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0058 : CellCertificate := {
  arc := arc017
  norm := norm0058
  time := time0058
  geometry := ⟨(1/2),(259701/500000),(957469/1000000),(170397/200000)⟩
  tangent := ⟨98548,16389,127097⟩
}
theorem cell0058_valid : cell0058.Valid where
  arc := arc017_valid
  norm := norm0058_valid
  time := time0058_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0059 : CellCertificate := {
  arc := arc027
  norm := norm0059
  time := time0059
  geometry := ⟨(11/20),(162939/250000),(38569/40000),(417491/500000)⟩
  tangent := ⟨98574,16399,127077⟩
}
theorem cell0059_valid : cell0059.Valid where
  arc := arc027_valid
  norm := norm0059_valid
  time := time0059_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

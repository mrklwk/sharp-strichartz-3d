module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch006
import all Strichartz.RadialEndpoint30NormBatch006
public import Strichartz.RadialAssembly30TimeBatch006
import all Strichartz.RadialAssembly30TimeBatch006

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0060 : CellCertificate := {
  arc := arc069
  norm := norm0060
  time := time0060
  geometry := ⟨(3/5),(355437/500000),(963821/1000000),(825079/1000000)⟩
  tangent := ⟨98558,16393,127089⟩
}
theorem cell0060_valid : cell0060.Valid where
  arc := arc069_valid
  norm := norm0060_valid
  time := time0060_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0061 : CellCertificate := {
  arc := arc095
  norm := norm0061
  time := time0061
  geometry := ⟨(17/25),(753323/1000000),(960347/1000000),(51141/62500)⟩
  tangent := ⟨98588,16405,127064⟩
}
theorem cell0061_valid : cell0061.Valid where
  arc := arc095_valid
  norm := norm0061_valid
  time := time0061_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0062 : CellCertificate := {
  arc := arc105
  norm := norm0062
  time := time0062
  geometry := ⟨(4/5),(80961/100000),(476413/500000),(203473/250000)⟩
  tangent := ⟨98571,16398,127079⟩
}
theorem cell0062_valid : cell0062.Valid where
  arc := arc105_valid
  norm := norm0062_valid
  time := time0062_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0063 : CellCertificate := {
  arc := arc107
  norm := norm0063
  time := time0063
  geometry := ⟨1,(109961/125000),(940309/1000000),(816719/1000000)⟩
  tangent := ⟨98626,16420,127032⟩
}
theorem cell0063_valid : cell0063.Valid where
  arc := arc107_valid
  norm := norm0063_valid
  time := time0063_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0064 : CellCertificate := {
  arc := arc000
  norm := norm0064
  time := time0064
  geometry := ⟨(41/100),(144409/250000),(750631/1000000),(825427/1000000)⟩
  tangent := ⟨267000,103628,64101⟩
}
theorem cell0064_valid : cell0064.Valid where
  arc := arc000_valid
  norm := norm0064_valid
  time := time0064_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0065 : CellCertificate := {
  arc := arc009
  norm := norm0065
  time := time0065
  geometry := ⟨(23/50),(56647/100000),(457249/500000),(424049/500000)⟩
  tangent := ⟨98517,16377,127122⟩
}
theorem cell0065_valid : cell0065.Valid where
  arc := arc009_valid
  norm := norm0065_valid
  time := time0065_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0066 : CellCertificate := {
  arc := arc017
  norm := norm0066
  time := time0066
  geometry := ⟨(1/2),(65601/125000),(957773/1000000),(53269/62500)⟩
  tangent := ⟨98554,16392,127090⟩
}
theorem cell0066_valid : cell0066.Valid where
  arc := arc017_valid
  norm := norm0066_valid
  time := time0066_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0067 : CellCertificate := {
  arc := arc027
  norm := norm0067
  time := time0067
  geometry := ⟨(11/20),(40959/62500),(964073/1000000),(83539/100000)⟩
  tangent := ⟨98558,16393,127089⟩
}
theorem cell0067_valid : cell0067.Valid where
  arc := arc027_valid
  norm := norm0067_valid
  time := time0067_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0068 : CellCertificate := {
  arc := arc069
  norm := norm0068
  time := time0068
  geometry := ⟨(3/5),(35681/50000),(60221/62500),(825527/1000000)⟩
  tangent := ⟨98654,16431,127009⟩
}
theorem cell0068_valid : cell0068.Valid where
  arc := arc069_valid
  norm := norm0068_valid
  time := time0068_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0069 : CellCertificate := {
  arc := arc095
  norm := norm0069
  time := time0069
  geometry := ⟨(17/25),(754781/1000000),(960041/1000000),(81889/100000)⟩
  tangent := ⟨98904,16529,126805⟩
}
theorem cell0069_valid : cell0069.Valid where
  arc := arc095_valid
  norm := norm0069_valid
  time := time0069_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

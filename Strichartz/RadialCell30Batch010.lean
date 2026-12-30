module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch010
import all Strichartz.RadialEndpoint30NormBatch010
public import Strichartz.RadialAssembly30TimeBatch010
import all Strichartz.RadialAssembly30TimeBatch010

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0100 : CellCertificate := {
  arc := arc069
  norm := norm0100
  time := time0100
  geometry := ⟨(3/5),(722863/1000000),(481247/500000),(10349/12500)⟩
  tangent := ⟨100218,17043,125763⟩
}
theorem cell0100_valid : cell0100.Valid where
  arc := arc069_valid
  norm := norm0100_valid
  time := time0100_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0101 : CellCertificate := {
  arc := arc095
  norm := norm0101
  time := time0101
  geometry := ⟨(17/25),(381091/500000),(23969/25000),(410807/500000)⟩
  tangent := ⟨100116,17003,125843⟩
}
theorem cell0101_valid : cell0101.Valid where
  arc := arc095_valid
  norm := norm0101_valid
  time := time0101_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0102 : CellCertificate := {
  arc := arc105
  norm := norm0102
  time := time0102
  geometry := ⟨(4/5),(32657/40000),(237729/250000),(817727/1000000)⟩
  tangent := ⟨100160,17020,125809⟩
}
theorem cell0102_valid : cell0102.Valid where
  arc := arc105_valid
  norm := norm0102_valid
  time := time0102_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0103 : CellCertificate := {
  arc := arc107
  norm := norm0103
  time := time0103
  geometry := ⟨1,(347271/500000),(469049/500000),(205173/250000)⟩
  tangent := ⟨101680,17624,124623⟩
}
theorem cell0103_valid : cell0103.Valid where
  arc := arc107_valid
  norm := norm0103_valid
  time := time0103_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0104 : CellCertificate := {
  arc := arc000
  norm := norm0104
  time := time0104
  geometry := ⟨(41/100),(577633/1000000),(750729/1000000),(411369/500000)⟩
  tangent := ⟨267000,103628,64101⟩
}
theorem cell0104_valid : cell0104.Valid where
  arc := arc000_valid
  norm := norm0104_valid
  time := time0104_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0105 : CellCertificate := {
  arc := arc009
  norm := norm0105
  time := time0105
  geometry := ⟨(23/50),(140719/250000),(175033/200000),(13364/15625)⟩
  tangent := ⟨100105,16998,125854⟩
}
theorem cell0105_valid : cell0105.Valid where
  arc := arc009_valid
  norm := norm0105_valid
  time := time0105_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0106 : CellCertificate := {
  arc := arc017
  norm := norm0106
  time := time0106
  geometry := ⟨(1/2),(55853/100000),(119857/125000),(10663/12500)⟩
  tangent := ⟨100144,17014,125821⟩
}
theorem cell0106_valid : cell0106.Valid where
  arc := arc017_valid
  norm := norm0106_valid
  time := time0106_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0107 : CellCertificate := {
  arc := arc027
  norm := norm0107
  time := time0107
  geometry := ⟨(11/20),(674409/1000000),(96327/100000),(20933/25000)⟩
  tangent := ⟨100613,17201,125447⟩
}
theorem cell0107_valid : cell0107.Valid where
  arc := arc027_valid
  norm := norm0107_valid
  time := time0107_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0108 : CellCertificate := {
  arc := arc069
  norm := norm0108
  time := time0108
  geometry := ⟨(3/5),(725031/1000000),(962223/1000000),(20713/25000)⟩
  tangent := ⟨100872,17303,125247⟩
}
theorem cell0108_valid : cell0108.Valid where
  arc := arc069_valid
  norm := norm0108_valid
  time := time0108_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0109 : CellCertificate := {
  arc := arc095
  norm := norm0109
  time := time0109
  geometry := ⟨(17/25),(11939/15625),(239613/250000),(205549/250000)⟩
  tangent := ⟨101515,17559,124747⟩
}
theorem cell0109_valid : cell0109.Valid where
  arc := arc095_valid
  norm := norm0109_valid
  time := time0109_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

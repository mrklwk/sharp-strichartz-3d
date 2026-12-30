module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch196
import all Strichartz.RadialEndpoint30NormBatch196
public import Strichartz.RadialAssembly30TimeBatch196
import all Strichartz.RadialAssembly30TimeBatch196

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1960 : CellCertificate := {
  arc := arc000
  norm := norm1960
  time := time1960
  geometry := ⟨(41/200),(107947/200000),(242047/250000),(864547/1000000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1960_valid : cell1960.Valid where
  arc := arc000_valid
  norm := norm1960_valid
  time := time1960_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1961 : CellCertificate := {
  arc := arc004
  norm := norm1961
  time := time1961
  geometry := ⟨(123/400),(107947/200000),(242047/250000),(864547/1000000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1961_valid : cell1961.Valid where
  arc := arc004_valid
  norm := norm1961_valid
  time := time1961_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1962 : CellCertificate := {
  arc := arc005
  norm := norm1962
  time := time1962
  geometry := ⟨(287/800),(107947/200000),(242047/250000),(864547/1000000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1962_valid : cell1962.Valid where
  arc := arc005_valid
  norm := norm1962_valid
  time := time1962_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1963 : CellCertificate := {
  arc := arc006
  norm := norm1963
  time := time1963
  geometry := ⟨(41/100),(107947/200000),(242047/250000),(864547/1000000)⟩
  tangent := ⟨135640,33094,103461⟩
}
theorem cell1963_valid : cell1963.Valid where
  arc := arc006_valid
  norm := norm1963_valid
  time := time1963_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1964 : CellCertificate := {
  arc := arc009
  norm := norm1964
  time := time1964
  geometry := ⟨(169/400),(328871/500000),(24083/25000),(442621/500000)⟩
  tangent := ⟨147125,38970,98012⟩
}
theorem cell1964_valid : cell1964.Valid where
  arc := arc009_valid
  norm := norm1964_valid
  time := time1964_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1965 : CellCertificate := {
  arc := arc010
  norm := norm1965
  time := time1965
  geometry := ⟨(87/200),(328871/500000),(24083/25000),(442621/500000)⟩
  tangent := ⟨147125,38970,98012⟩
}
theorem cell1965_valid : cell1965.Valid where
  arc := arc010_valid
  norm := norm1965_valid
  time := time1965_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1966 : CellCertificate := {
  arc := arc012
  norm := norm1966
  time := time1966
  geometry := ⟨(179/400),(328871/500000),(24083/25000),(442621/500000)⟩
  tangent := ⟨147125,38970,98012⟩
}
theorem cell1966_valid : cell1966.Valid where
  arc := arc012_valid
  norm := norm1966_valid
  time := time1966_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1967 : CellCertificate := {
  arc := arc014
  norm := norm1967
  time := time1967
  geometry := ⟨(363/800),(328871/500000),(24083/25000),(442621/500000)⟩
  tangent := ⟨147125,38970,98012⟩
}
theorem cell1967_valid : cell1967.Valid where
  arc := arc014_valid
  norm := norm1967_valid
  time := time1967_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1968 : CellCertificate := {
  arc := arc015
  norm := norm1968
  time := time1968
  geometry := ⟨(23/50),(328871/500000),(24083/25000),(442621/500000)⟩
  tangent := ⟨147125,38970,98012⟩
}
theorem cell1968_valid : cell1968.Valid where
  arc := arc015_valid
  norm := norm1968_valid
  time := time1968_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1969 : CellCertificate := {
  arc := arc017
  norm := norm1969
  time := time1969
  geometry := ⟨(93/200),(361453/500000),(192979/200000),(27349/31250)⟩
  tangent := ⟨148334,39601,97477⟩
}
theorem cell1969_valid : cell1969.Valid where
  arc := arc017_valid
  norm := norm1969_valid
  time := time1969_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

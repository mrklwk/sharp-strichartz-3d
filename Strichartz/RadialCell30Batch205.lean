module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch205
import all Strichartz.RadialEndpoint30NormBatch205
public import Strichartz.RadialAssembly30TimeBatch205
import all Strichartz.RadialAssembly30TimeBatch205

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2050 : CellCertificate := {
  arc := arc012
  norm := norm2050
  time := time2050
  geometry := ⟨(353/800),(32839/50000),(967711/1000000),(877199/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2050_valid : cell2050.Valid where
  arc := arc012_valid
  norm := norm2050_valid
  time := time2050_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2051 : CellCertificate := {
  arc := arc013
  norm := norm2051
  time := time2051
  geometry := ⟨(179/400),(32839/50000),(967711/1000000),(877199/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2051_valid : cell2051.Valid where
  arc := arc013_valid
  norm := norm2051_valid
  time := time2051_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2052 : CellCertificate := {
  arc := arc014
  norm := norm2052
  time := time2052
  geometry := ⟨(363/800),(32839/50000),(967711/1000000),(877199/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2052_valid : cell2052.Valid where
  arc := arc014_valid
  norm := norm2052_valid
  time := time2052_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2053 : CellCertificate := {
  arc := arc015
  norm := norm2053
  time := time2053
  geometry := ⟨(45687/100000),(32839/50000),(967711/1000000),(877199/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2053_valid : cell2053.Valid where
  arc := arc015_valid
  norm := norm2053_valid
  time := time2053_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2054 : CellCertificate := {
  arc := arc016
  norm := norm2054
  time := time2054
  geometry := ⟨(23/50),(32839/50000),(967711/1000000),(877199/1000000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2054_valid : cell2054.Valid where
  arc := arc016_valid
  norm := norm2054_valid
  time := time2054_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2055 : CellCertificate := {
  arc := arc017
  norm := norm2055
  time := time2055
  geometry := ⟨(93/200),(716829/1000000),(968637/1000000),(867609/1000000)⟩
  tangent := ⟨147750,39296,97735⟩
}
theorem cell2055_valid : cell2055.Valid where
  arc := arc017_valid
  norm := norm2055_valid
  time := time2055_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2056 : CellCertificate := {
  arc := arc018
  norm := norm2056
  time := time2056
  geometry := ⟨(47/100),(716829/1000000),(968637/1000000),(867609/1000000)⟩
  tangent := ⟨147750,39296,97735⟩
}
theorem cell2056_valid : cell2056.Valid where
  arc := arc018_valid
  norm := norm2056_valid
  time := time2056_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2057 : CellCertificate := {
  arc := arc019
  norm := norm2057
  time := time2057
  geometry := ⟨(19/40),(716829/1000000),(968637/1000000),(867609/1000000)⟩
  tangent := ⟨147750,39296,97735⟩
}
theorem cell2057_valid : cell2057.Valid where
  arc := arc019_valid
  norm := norm2057_valid
  time := time2057_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2058 : CellCertificate := {
  arc := arc020
  norm := norm2058
  time := time2058
  geometry := ⟨(12/25),(716829/1000000),(968637/1000000),(867609/1000000)⟩
  tangent := ⟨147750,39296,97735⟩
}
theorem cell2058_valid : cell2058.Valid where
  arc := arc020_valid
  norm := norm2058_valid
  time := time2058_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2059 : CellCertificate := {
  arc := arc021
  norm := norm2059
  time := time2059
  geometry := ⟨(97/200),(716829/1000000),(968637/1000000),(867609/1000000)⟩
  tangent := ⟨147750,39296,97735⟩
}
theorem cell2059_valid : cell2059.Valid where
  arc := arc021_valid
  norm := norm2059_valid
  time := time2059_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

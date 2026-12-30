module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch214
import all Strichartz.RadialEndpoint30NormBatch214
public import Strichartz.RadialAssembly30TimeBatch214
import all Strichartz.RadialAssembly30TimeBatch214

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2140 : CellCertificate := {
  arc := arc013
  norm := norm2140
  time := time2140
  geometry := ⟨(179/400),(327987/500000),(485969/500000),(434497/500000)⟩
  tangent := ⟨146002,38385,98517⟩
}
theorem cell2140_valid : cell2140.Valid where
  arc := arc013_valid
  norm := norm2140_valid
  time := time2140_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2141 : CellCertificate := {
  arc := arc014
  norm := norm2141
  time := time2141
  geometry := ⟨(363/800),(327987/500000),(485969/500000),(434497/500000)⟩
  tangent := ⟨146002,38385,98517⟩
}
theorem cell2141_valid : cell2141.Valid where
  arc := arc014_valid
  norm := norm2141_valid
  time := time2141_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2142 : CellCertificate := {
  arc := arc015
  norm := norm2142
  time := time2142
  geometry := ⟨(45687/100000),(327987/500000),(485969/500000),(434497/500000)⟩
  tangent := ⟨146002,38385,98517⟩
}
theorem cell2142_valid : cell2142.Valid where
  arc := arc015_valid
  norm := norm2142_valid
  time := time2142_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2143 : CellCertificate := {
  arc := arc016
  norm := norm2143
  time := time2143
  geometry := ⟨(23/50),(327987/500000),(485969/500000),(434497/500000)⟩
  tangent := ⟨146002,38385,98517⟩
}
theorem cell2143_valid : cell2143.Valid where
  arc := arc016_valid
  norm := norm2143_valid
  time := time2143_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2144 : CellCertificate := {
  arc := arc017
  norm := norm2144
  time := time2144
  geometry := ⟨(93/200),(710909/1000000),(194453/200000),(2687/3125)⟩
  tangent := ⟨147124,38969,98014⟩
}
theorem cell2144_valid : cell2144.Valid where
  arc := arc017_valid
  norm := norm2144_valid
  time := time2144_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2145 : CellCertificate := {
  arc := arc018
  norm := norm2145
  time := time2145
  geometry := ⟨(47/100),(710909/1000000),(194453/200000),(2687/3125)⟩
  tangent := ⟨147124,38969,98014⟩
}
theorem cell2145_valid : cell2145.Valid where
  arc := arc018_valid
  norm := norm2145_valid
  time := time2145_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2146 : CellCertificate := {
  arc := arc019
  norm := norm2146
  time := time2146
  geometry := ⟨(19/40),(710909/1000000),(194453/200000),(2687/3125)⟩
  tangent := ⟨147124,38969,98014⟩
}
theorem cell2146_valid : cell2146.Valid where
  arc := arc019_valid
  norm := norm2146_valid
  time := time2146_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2147 : CellCertificate := {
  arc := arc020
  norm := norm2147
  time := time2147
  geometry := ⟨(12/25),(710909/1000000),(194453/200000),(2687/3125)⟩
  tangent := ⟨147124,38969,98014⟩
}
theorem cell2147_valid : cell2147.Valid where
  arc := arc020_valid
  norm := norm2147_valid
  time := time2147_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2148 : CellCertificate := {
  arc := arc021
  norm := norm2148
  time := time2148
  geometry := ⟨(97/200),(710909/1000000),(194453/200000),(2687/3125)⟩
  tangent := ⟨147124,38969,98014⟩
}
theorem cell2148_valid : cell2148.Valid where
  arc := arc021_valid
  norm := norm2148_valid
  time := time2148_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2149 : CellCertificate := {
  arc := arc022
  norm := norm2149
  time := time2149
  geometry := ⟨(49/100),(710909/1000000),(194453/200000),(2687/3125)⟩
  tangent := ⟨147124,38969,98014⟩
}
theorem cell2149_valid : cell2149.Valid where
  arc := arc022_valid
  norm := norm2149_valid
  time := time2149_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

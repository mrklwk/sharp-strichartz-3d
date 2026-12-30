module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch004
import all Strichartz.RadialEndpoint30NormBatch004
public import Strichartz.RadialAssembly30TimeBatch004
import all Strichartz.RadialAssembly30TimeBatch004

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0040 : CellCertificate := {
  arc := arc000
  norm := norm0040
  time := time0040
  geometry := ⟨(41/100),(18051/31250),(375151/500000),(206483/250000)⟩
  tangent := ⟨267000,103628,64101⟩
}
theorem cell0040_valid : cell0040.Valid where
  arc := arc000_valid
  norm := norm0040_valid
  time := time0040_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0041 : CellCertificate := {
  arc := arc009
  norm := norm0041
  time := time0041
  geometry := ⟨(23/50),(56507/100000),(809429/1000000),(106627/125000)⟩
  tangent := ⟨97014,15799,128349⟩
}
theorem cell0041_valid : cell0041.Valid where
  arc := arc009_valid
  norm := norm0041_valid
  time := time0041_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0042 : CellCertificate := {
  arc := arc017
  norm := norm0042
  time := time0042
  geometry := ⟨(1/2),(511793/1000000),(956779/1000000),(106401/125000)⟩
  tangent := ⟨97022,15802,128343⟩
}
theorem cell0042_valid : cell0042.Valid where
  arc := arc017_valid
  norm := norm0042_valid
  time := time0042_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0043 : CellCertificate := {
  arc := arc027
  norm := norm0043
  time := time0043
  geometry := ⟨(11/20),(644577/1000000),(482263/500000),(208631/250000)⟩
  tangent := ⟨97282,15902,128126⟩
}
theorem cell0043_valid : cell0043.Valid where
  arc := arc027_valid
  norm := norm0043_valid
  time := time0043_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0044 : CellCertificate := {
  arc := arc069
  norm := norm0044
  time := time0044
  geometry := ⟨(3/5),(352989/500000),(964353/1000000),(206047/250000)⟩
  tangent := ⟨97112,15837,128266⟩
}
theorem cell0044_valid : cell0044.Valid where
  arc := arc069_valid
  norm := norm0044_valid
  time := time0044_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0045 : CellCertificate := {
  arc := arc095
  norm := norm0045
  time := time0045
  geometry := ⟨(17/25),(374739/500000),(960969/1000000),(816921/1000000)⟩
  tangent := ⟨98366,16319,127243⟩
}
theorem cell0045_valid : cell0045.Valid where
  arc := arc095_valid
  norm := norm0045_valid
  time := time0045_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0046 : CellCertificate := {
  arc := arc105
  norm := norm0046
  time := time0046
  geometry := ⟨(4/5),(403461/500000),(953543/1000000),(812609/1000000)⟩
  tangent := ⟨98538,16385,127106⟩
}
theorem cell0046_valid : cell0046.Valid where
  arc := arc105_valid
  norm := norm0046_valid
  time := time0046_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0047 : CellCertificate := {
  arc := arc107
  norm := norm0047
  time := time0047
  geometry := ⟨1,(438791/500000),(470599/500000),(12737/15625)⟩
  tangent := ⟨98559,16394,127086⟩
}
theorem cell0047_valid : cell0047.Valid where
  arc := arc107_valid
  norm := norm0047_valid
  time := time0047_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0048 : CellCertificate := {
  arc := arc000
  norm := norm0048
  time := time0048
  geometry := ⟨(41/100),(115527/200000),(150993/200000),(51627/62500)⟩
  tangent := ⟨267000,103628,64101⟩
}
theorem cell0048_valid : cell0048.Valid where
  arc := arc000_valid
  norm := norm0048_valid
  time := time0048_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0049 : CellCertificate := {
  arc := arc009
  norm := norm0049
  time := time0049
  geometry := ⟨(23/50),(565761/1000000),(811679/1000000),(213343/250000)⟩
  tangent := ⟨97024,15803,128340⟩
}
theorem cell0049_valid : cell0049.Valid where
  arc := arc009_valid
  norm := norm0049_valid
  time := time0049_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

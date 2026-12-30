module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch140
import all Strichartz.RadialEndpoint30NormBatch140
public import Strichartz.RadialAssembly30TimeBatch140
import all Strichartz.RadialAssembly30TimeBatch140

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1400 : CellCertificate := {
  arc := arc105
  norm := norm1400
  time := time1400
  geometry := ⟨(4/5),(423999/500000),(936651/1000000),(860947/1000000)⟩
  tangent := ⟨131668,31123,105508⟩
}
theorem cell1400_valid : cell1400.Valid where
  arc := arc105_valid
  norm := norm1400_valid
  time := time1400_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1401 : CellCertificate := {
  arc := arc107
  norm := norm1401
  time := time1401
  geometry := ⟨1,(69/100),(463467/500000),(425971/500000)⟩
  tangent := ⟨125943,28345,108629⟩
}
theorem cell1401_valid : cell1401.Valid where
  arc := arc107_valid
  norm := norm1401_valid
  time := time1401_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1402 : CellCertificate := {
  arc := arc000
  norm := norm1402
  time := time1402
  geometry := ⟨(41/200),(550327/1000000),(481479/500000),(865097/1000000)⟩
  tangent := ⟨122165,26557,110807⟩
}
theorem cell1402_valid : cell1402.Valid where
  arc := arc000_valid
  norm := norm1402_valid
  time := time1402_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1403 : CellCertificate := {
  arc := arc004
  norm := norm1403
  time := time1403
  geometry := ⟨(123/400),(550327/1000000),(481479/500000),(865097/1000000)⟩
  tangent := ⟨122165,26557,110807⟩
}
theorem cell1403_valid : cell1403.Valid where
  arc := arc004_valid
  norm := norm1403_valid
  time := time1403_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1404 : CellCertificate := {
  arc := arc005
  norm := norm1404
  time := time1404
  geometry := ⟨(287/800),(550327/1000000),(481479/500000),(865097/1000000)⟩
  tangent := ⟨122165,26557,110807⟩
}
theorem cell1404_valid : cell1404.Valid where
  arc := arc005_valid
  norm := norm1404_valid
  time := time1404_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1405 : CellCertificate := {
  arc := arc006
  norm := norm1405
  time := time1405
  geometry := ⟨(41/100),(550327/1000000),(481479/500000),(865097/1000000)⟩
  tangent := ⟨122165,26557,110807⟩
}
theorem cell1405_valid : cell1405.Valid where
  arc := arc006_valid
  norm := norm1405_valid
  time := time1405_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1406 : CellCertificate := {
  arc := arc009
  norm := norm1406
  time := time1406
  geometry := ⟨(87/200),(124473/200000),(192223/200000),(174273/200000)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1406_valid : cell1406.Valid where
  arc := arc009_valid
  norm := norm1406_valid
  time := time1406_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1407 : CellCertificate := {
  arc := arc012
  norm := norm1407
  time := time1407
  geometry := ⟨(179/400),(124473/200000),(192223/200000),(174273/200000)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1407_valid : cell1407.Valid where
  arc := arc012_valid
  norm := norm1407_valid
  time := time1407_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1408 : CellCertificate := {
  arc := arc014
  norm := norm1408
  time := time1408
  geometry := ⟨(23/50),(124473/200000),(192223/200000),(174273/200000)⟩
  tangent := ⟨127795,29235,107596⟩
}
theorem cell1408_valid : cell1408.Valid where
  arc := arc014_valid
  norm := norm1408_valid
  time := time1408_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1409 : CellCertificate := {
  arc := arc017
  norm := norm1409
  time := time1409
  geometry := ⟨(47/100),(715153/1000000),(957653/1000000),(874929/1000000)⟩
  tangent := ⟨131695,31136,105494⟩
}
theorem cell1409_valid : cell1409.Valid where
  arc := arc017_valid
  norm := norm1409_valid
  time := time1409_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

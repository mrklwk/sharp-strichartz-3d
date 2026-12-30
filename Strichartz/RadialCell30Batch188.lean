module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch188
import all Strichartz.RadialEndpoint30NormBatch188
public import Strichartz.RadialAssembly30TimeBatch188
import all Strichartz.RadialAssembly30TimeBatch188

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1880 : CellCertificate := {
  arc := arc004
  norm := norm1880
  time := time1880
  geometry := ⟨(123/400),(537153/1000000),(48421/50000),(172251/200000)⟩
  tangent := ⟨133641,32098,104479⟩
}
theorem cell1880_valid : cell1880.Valid where
  arc := arc004_valid
  norm := norm1880_valid
  time := time1880_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1881 : CellCertificate := {
  arc := arc005
  norm := norm1881
  time := time1881
  geometry := ⟨(287/800),(537153/1000000),(48421/50000),(172251/200000)⟩
  tangent := ⟨133641,32098,104479⟩
}
theorem cell1881_valid : cell1881.Valid where
  arc := arc005_valid
  norm := norm1881_valid
  time := time1881_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1882 : CellCertificate := {
  arc := arc006
  norm := norm1882
  time := time1882
  geometry := ⟨(41/100),(537153/1000000),(48421/50000),(172251/200000)⟩
  tangent := ⟨133641,32098,104479⟩
}
theorem cell1882_valid : cell1882.Valid where
  arc := arc006_valid
  norm := norm1882_valid
  time := time1882_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1883 : CellCertificate := {
  arc := arc009
  norm := norm1883
  time := time1883
  geometry := ⟨(169/400),(130637/200000),(481179/500000),(110641/125000)⟩
  tangent := ⟨145430,38088,98776⟩
}
theorem cell1883_valid : cell1883.Valid where
  arc := arc009_valid
  norm := norm1883_valid
  time := time1883_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1884 : CellCertificate := {
  arc := arc010
  norm := norm1884
  time := time1884
  geometry := ⟨(87/200),(130637/200000),(481179/500000),(110641/125000)⟩
  tangent := ⟨145430,38088,98776⟩
}
theorem cell1884_valid : cell1884.Valid where
  arc := arc010_valid
  norm := norm1884_valid
  time := time1884_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1885 : CellCertificate := {
  arc := arc012
  norm := norm1885
  time := time1885
  geometry := ⟨(179/400),(130637/200000),(481179/500000),(110641/125000)⟩
  tangent := ⟨145430,38088,98776⟩
}
theorem cell1885_valid : cell1885.Valid where
  arc := arc012_valid
  norm := norm1885_valid
  time := time1885_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1886 : CellCertificate := {
  arc := arc014
  norm := norm1886
  time := time1886
  geometry := ⟨(363/800),(130637/200000),(481179/500000),(110641/125000)⟩
  tangent := ⟨145430,38088,98776⟩
}
theorem cell1886_valid : cell1886.Valid where
  arc := arc014_valid
  norm := norm1886_valid
  time := time1886_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1887 : CellCertificate := {
  arc := arc015
  norm := norm1887
  time := time1887
  geometry := ⟨(23/50),(130637/200000),(481179/500000),(110641/125000)⟩
  tangent := ⟨145430,38088,98776⟩
}
theorem cell1887_valid : cell1887.Valid where
  arc := arc015_valid
  norm := norm1887_valid
  time := time1887_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1888 : CellCertificate := {
  arc := arc017
  norm := norm1888
  time := time1888
  geometry := ⟨(93/200),(728897/1000000),(60071/62500),(110311/125000)⟩
  tangent := ⟨148613,39747,97354⟩
}
theorem cell1888_valid : cell1888.Valid where
  arc := arc017_valid
  norm := norm1888_valid
  time := time1888_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1889 : CellCertificate := {
  arc := arc018
  norm := norm1889
  time := time1889
  geometry := ⟨(47/100),(728897/1000000),(60071/62500),(110311/125000)⟩
  tangent := ⟨148613,39747,97354⟩
}
theorem cell1889_valid : cell1889.Valid where
  arc := arc018_valid
  norm := norm1889_valid
  time := time1889_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch193
import all Strichartz.RadialEndpoint30NormBatch193
public import Strichartz.RadialAssembly30TimeBatch193
import all Strichartz.RadialAssembly30TimeBatch193

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1930 : CellCertificate := {
  arc := arc019
  norm := norm1930
  time := time1930
  geometry := ⟨(19/40),(725847/1000000),(963049/1000000),(439443/500000)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell1930_valid : cell1930.Valid where
  arc := arc019_valid
  norm := norm1930_valid
  time := time1930_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1931 : CellCertificate := {
  arc := arc020
  norm := norm1931
  time := time1931
  geometry := ⟨(12/25),(725847/1000000),(963049/1000000),(439443/500000)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell1931_valid : cell1931.Valid where
  arc := arc020_valid
  norm := norm1931_valid
  time := time1931_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1932 : CellCertificate := {
  arc := arc021
  norm := norm1932
  time := time1932
  geometry := ⟨(97/200),(725847/1000000),(963049/1000000),(439443/500000)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell1932_valid : cell1932.Valid where
  arc := arc021_valid
  norm := norm1932_valid
  time := time1932_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1933 : CellCertificate := {
  arc := arc022
  norm := norm1933
  time := time1933
  geometry := ⟨(49/100),(725847/1000000),(963049/1000000),(439443/500000)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell1933_valid : cell1933.Valid where
  arc := arc022_valid
  norm := norm1933_valid
  time := time1933_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1934 : CellCertificate := {
  arc := arc023
  norm := norm1934
  time := time1934
  geometry := ⟨(99/200),(725847/1000000),(963049/1000000),(439443/500000)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell1934_valid : cell1934.Valid where
  arc := arc023_valid
  norm := norm1934_valid
  time := time1934_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1935 : CellCertificate := {
  arc := arc025
  norm := norm1935
  time := time1935
  geometry := ⟨(199/400),(725847/1000000),(963049/1000000),(439443/500000)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell1935_valid : cell1935.Valid where
  arc := arc025_valid
  norm := norm1935_valid
  time := time1935_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1936 : CellCertificate := {
  arc := arc026
  norm := norm1936
  time := time1936
  geometry := ⟨(1/2),(725847/1000000),(963049/1000000),(439443/500000)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell1936_valid : cell1936.Valid where
  arc := arc026_valid
  norm := norm1936_valid
  time := time1936_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1937 : CellCertificate := {
  arc := arc027
  norm := norm1937
  time := time1937
  geometry := ⟨(6289/12500),(755579/1000000),(961339/1000000),(218217/250000)⟩
  tangent := ⟨149030,39966,97171⟩
}
theorem cell1937_valid : cell1937.Valid where
  arc := arc027_valid
  norm := norm1937_valid
  time := time1937_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1938 : CellCertificate := {
  arc := arc029
  norm := norm1938
  time := time1938
  geometry := ⟨(81/160),(755579/1000000),(961339/1000000),(218217/250000)⟩
  tangent := ⟨149030,39966,97171⟩
}
theorem cell1938_valid : cell1938.Valid where
  arc := arc029_valid
  norm := norm1938_valid
  time := time1938_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1939 : CellCertificate := {
  arc := arc031
  norm := norm1939
  time := time1939
  geometry := ⟨(50937/100000),(755579/1000000),(961339/1000000),(218217/250000)⟩
  tangent := ⟨149030,39966,97171⟩
}
theorem cell1939_valid : cell1939.Valid where
  arc := arc031_valid
  norm := norm1939_valid
  time := time1939_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

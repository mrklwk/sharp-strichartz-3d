module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch194
import all Strichartz.RadialEndpoint30NormBatch194
public import Strichartz.RadialAssembly30TimeBatch194
import all Strichartz.RadialAssembly30TimeBatch194

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1940 : CellCertificate := {
  arc := arc033
  norm := norm1940
  time := time1940
  geometry := ⟨(41/80),(755579/1000000),(961339/1000000),(218217/250000)⟩
  tangent := ⟨149030,39966,97171⟩
}
theorem cell1940_valid : cell1940.Valid where
  arc := arc033_valid
  norm := norm1940_valid
  time := time1940_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1941 : CellCertificate := {
  arc := arc035
  norm := norm1941
  time := time1941
  geometry := ⟨(83/160),(755579/1000000),(961339/1000000),(218217/250000)⟩
  tangent := ⟨149030,39966,97171⟩
}
theorem cell1941_valid : cell1941.Valid where
  arc := arc035_valid
  norm := norm1941_valid
  time := time1941_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1942 : CellCertificate := {
  arc := arc037
  norm := norm1942
  time := time1942
  geometry := ⟨(21/40),(755579/1000000),(961339/1000000),(218217/250000)⟩
  tangent := ⟨149030,39966,97171⟩
}
theorem cell1942_valid : cell1942.Valid where
  arc := arc037_valid
  norm := norm1942_valid
  time := time1942_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1943 : CellCertificate := {
  arc := arc039
  norm := norm1943
  time := time1943
  geometry := ⟨(17/32),(755579/1000000),(961339/1000000),(218217/250000)⟩
  tangent := ⟨149030,39966,97171⟩
}
theorem cell1943_valid : cell1943.Valid where
  arc := arc039_valid
  norm := norm1943_valid
  time := time1943_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1944 : CellCertificate := {
  arc := arc043
  norm := norm1944
  time := time1944
  geometry := ⟨(43/80),(755579/1000000),(961339/1000000),(218217/250000)⟩
  tangent := ⟨149030,39966,97171⟩
}
theorem cell1944_valid : cell1944.Valid where
  arc := arc043_valid
  norm := norm1944_valid
  time := time1944_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1945 : CellCertificate := {
  arc := arc047
  norm := norm1945
  time := time1945
  geometry := ⟨(27031/50000),(755579/1000000),(961339/1000000),(218217/250000)⟩
  tangent := ⟨149030,39966,97171⟩
}
theorem cell1945_valid : cell1945.Valid where
  arc := arc047_valid
  norm := norm1945_valid
  time := time1945_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1946 : CellCertificate := {
  arc := arc049
  norm := norm1946
  time := time1946
  geometry := ⟨(87/160),(755579/1000000),(961339/1000000),(218217/250000)⟩
  tangent := ⟨149030,39966,97171⟩
}
theorem cell1946_valid : cell1946.Valid where
  arc := arc049_valid
  norm := norm1946_valid
  time := time1946_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1947 : CellCertificate := {
  arc := arc053
  norm := norm1947
  time := time1947
  geometry := ⟨(54687/100000),(755579/1000000),(961339/1000000),(218217/250000)⟩
  tangent := ⟨149030,39966,97171⟩
}
theorem cell1947_valid : cell1947.Valid where
  arc := arc053_valid
  norm := norm1947_valid
  time := time1947_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1948 : CellCertificate := {
  arc := arc059
  norm := norm1948
  time := time1948
  geometry := ⟨(11/20),(755579/1000000),(961339/1000000),(218217/250000)⟩
  tangent := ⟨149030,39966,97171⟩
}
theorem cell1948_valid : cell1948.Valid where
  arc := arc059_valid
  norm := norm1948_valid
  time := time1948_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1949 : CellCertificate := {
  arc := arc069
  norm := norm1949
  time := time1949
  geometry := ⟨(89/160),(194667/250000),(191597/200000),(43413/50000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1949_valid : cell1949.Valid where
  arc := arc069_valid
  norm := norm1949_valid
  time := time1949_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

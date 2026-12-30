module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch192
import all Strichartz.RadialEndpoint30NormBatch192
public import Strichartz.RadialAssembly30TimeBatch192
import all Strichartz.RadialAssembly30TimeBatch192

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1920 : CellCertificate := {
  arc := arc004
  norm := norm1920
  time := time1920
  geometry := ⟨(123/400),(134687/250000),(968167/1000000),(863081/1000000)⟩
  tangent := ⟨133645,32100,104477⟩
}
theorem cell1920_valid : cell1920.Valid where
  arc := arc004_valid
  norm := norm1920_valid
  time := time1920_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1921 : CellCertificate := {
  arc := arc005
  norm := norm1921
  time := time1921
  geometry := ⟨(287/800),(134687/250000),(968167/1000000),(863081/1000000)⟩
  tangent := ⟨133645,32100,104477⟩
}
theorem cell1921_valid : cell1921.Valid where
  arc := arc005_valid
  norm := norm1921_valid
  time := time1921_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1922 : CellCertificate := {
  arc := arc006
  norm := norm1922
  time := time1922
  geometry := ⟨(41/100),(134687/250000),(968167/1000000),(863081/1000000)⟩
  tangent := ⟨133645,32100,104477⟩
}
theorem cell1922_valid : cell1922.Valid where
  arc := arc006_valid
  norm := norm1922_valid
  time := time1922_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1923 : CellCertificate := {
  arc := arc009
  norm := norm1923
  time := time1923
  geometry := ⟨(169/400),(656901/1000000),(962411/1000000),(443101/500000)⟩
  tangent := ⟨146582,38687,98255⟩
}
theorem cell1923_valid : cell1923.Valid where
  arc := arc009_valid
  norm := norm1923_valid
  time := time1923_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1924 : CellCertificate := {
  arc := arc010
  norm := norm1924
  time := time1924
  geometry := ⟨(87/200),(656901/1000000),(962411/1000000),(443101/500000)⟩
  tangent := ⟨146582,38687,98255⟩
}
theorem cell1924_valid : cell1924.Valid where
  arc := arc010_valid
  norm := norm1924_valid
  time := time1924_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1925 : CellCertificate := {
  arc := arc012
  norm := norm1925
  time := time1925
  geometry := ⟨(179/400),(656901/1000000),(962411/1000000),(443101/500000)⟩
  tangent := ⟨146582,38687,98255⟩
}
theorem cell1925_valid : cell1925.Valid where
  arc := arc012_valid
  norm := norm1925_valid
  time := time1925_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1926 : CellCertificate := {
  arc := arc014
  norm := norm1926
  time := time1926
  geometry := ⟨(363/800),(656901/1000000),(962411/1000000),(443101/500000)⟩
  tangent := ⟨146582,38687,98255⟩
}
theorem cell1926_valid : cell1926.Valid where
  arc := arc014_valid
  norm := norm1926_valid
  time := time1926_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1927 : CellCertificate := {
  arc := arc015
  norm := norm1927
  time := time1927
  geometry := ⟨(23/50),(656901/1000000),(962411/1000000),(443101/500000)⟩
  tangent := ⟨146582,38687,98255⟩
}
theorem cell1927_valid : cell1927.Valid where
  arc := arc015_valid
  norm := norm1927_valid
  time := time1927_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1928 : CellCertificate := {
  arc := arc017
  norm := norm1928
  time := time1928
  geometry := ⟨(93/200),(725847/1000000),(963049/1000000),(439443/500000)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell1928_valid : cell1928.Valid where
  arc := arc017_valid
  norm := norm1928_valid
  time := time1928_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1929 : CellCertificate := {
  arc := arc018
  norm := norm1929
  time := time1929
  geometry := ⟨(47/100),(725847/1000000),(963049/1000000),(439443/500000)⟩
  tangent := ⟨148348,39608,97471⟩
}
theorem cell1929_valid : cell1929.Valid where
  arc := arc018_valid
  norm := norm1929_valid
  time := time1929_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

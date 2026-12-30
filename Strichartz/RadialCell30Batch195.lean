module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch195
import all Strichartz.RadialEndpoint30NormBatch195
public import Strichartz.RadialAssembly30TimeBatch195
import all Strichartz.RadialAssembly30TimeBatch195

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1950 : CellCertificate := {
  arc := arc078
  norm := norm1950
  time := time1950
  geometry := ⟨(9/16),(194667/250000),(191597/200000),(43413/50000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1950_valid : cell1950.Valid where
  arc := arc078_valid
  norm := norm1950_valid
  time := time1950_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1951 : CellCertificate := {
  arc := arc082
  norm := norm1951
  time := time1951
  geometry := ⟨(91/160),(194667/250000),(191597/200000),(43413/50000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1951_valid : cell1951.Valid where
  arc := arc082_valid
  norm := norm1951_valid
  time := time1951_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1952 : CellCertificate := {
  arc := arc085
  norm := norm1952
  time := time1952
  geometry := ⟨(23/40),(194667/250000),(191597/200000),(43413/50000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1952_valid : cell1952.Valid where
  arc := arc085_valid
  norm := norm1952_valid
  time := time1952_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1953 : CellCertificate := {
  arc := arc087
  norm := norm1953
  time := time1953
  geometry := ⟨(47/80),(194667/250000),(191597/200000),(43413/50000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1953_valid : cell1953.Valid where
  arc := arc087_valid
  norm := norm1953_valid
  time := time1953_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1954 : CellCertificate := {
  arc := arc091
  norm := norm1954
  time := time1954
  geometry := ⟨(3/5),(194667/250000),(191597/200000),(43413/50000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1954_valid : cell1954.Valid where
  arc := arc091_valid
  norm := norm1954_valid
  time := time1954_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1955 : CellCertificate := {
  arc := arc095
  norm := norm1955
  time := time1955
  geometry := ⟨(31/50),(807801/1000000),(952601/1000000),(21621/25000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1955_valid : cell1955.Valid where
  arc := arc095_valid
  norm := norm1955_valid
  time := time1955_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1956 : CellCertificate := {
  arc := arc100
  norm := norm1956
  time := time1956
  geometry := ⟨(16/25),(807801/1000000),(952601/1000000),(21621/25000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1956_valid : cell1956.Valid where
  arc := arc100_valid
  norm := norm1956_valid
  time := time1956_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1957 : CellCertificate := {
  arc := arc102
  norm := norm1957
  time := time1957
  geometry := ⟨(17/25),(807801/1000000),(952601/1000000),(21621/25000)⟩
  tangent := ⟨149540,40233,96949⟩
}
theorem cell1957_valid : cell1957.Valid where
  arc := arc102_valid
  norm := norm1957_valid
  time := time1957_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1958 : CellCertificate := {
  arc := arc105
  norm := norm1958
  time := time1958
  geometry := ⟨(4/5),(170993/200000),(942581/1000000),(172829/200000)⟩
  tangent := ⟨150157,40557,96682⟩
}
theorem cell1958_valid : cell1958.Valid where
  arc := arc105_valid
  norm := norm1958_valid
  time := time1958_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1959 : CellCertificate := {
  arc := arc107
  norm := norm1959
  time := time1959
  geometry := ⟨1,(69/100),(11621/12500),(863921/1000000)⟩
  tangent := ⟨148942,39919,97211⟩
}
theorem cell1959_valid : cell1959.Valid where
  arc := arc107_valid
  norm := norm1959_valid
  time := time1959_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

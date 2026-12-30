module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch090
import all Strichartz.RadialEndpoint30NormBatch090
public import Strichartz.RadialAssembly30TimeBatch090
import all Strichartz.RadialAssembly30TimeBatch090

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0900 : CellCertificate := {
  arc := arc031
  norm := norm0900
  time := time0900
  geometry := ⟨(50937/100000),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0900_valid : cell0900.Valid where
  arc := arc031_valid
  norm := norm0900_valid
  time := time0900_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0901 : CellCertificate := {
  arc := arc033
  norm := norm0901
  time := time0901
  geometry := ⟨(41/80),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0901_valid : cell0901.Valid where
  arc := arc033_valid
  norm := norm0901_valid
  time := time0901_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0902 : CellCertificate := {
  arc := arc035
  norm := norm0902
  time := time0902
  geometry := ⟨(25781/50000),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0902_valid : cell0902.Valid where
  arc := arc035_valid
  norm := norm0902_valid
  time := time0902_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0903 : CellCertificate := {
  arc := arc036
  norm := norm0903
  time := time0903
  geometry := ⟨(83/160),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0903_valid : cell0903.Valid where
  arc := arc036_valid
  norm := norm0903_valid
  time := time0903_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0904 : CellCertificate := {
  arc := arc037
  norm := norm0904
  time := time0904
  geometry := ⟨(52187/100000),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0904_valid : cell0904.Valid where
  arc := arc037_valid
  norm := norm0904_valid
  time := time0904_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0905 : CellCertificate := {
  arc := arc038
  norm := norm0905
  time := time0905
  geometry := ⟨(21/40),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0905_valid : cell0905.Valid where
  arc := arc038_valid
  norm := norm0905_valid
  time := time0905_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0906 : CellCertificate := {
  arc := arc039
  norm := norm0906
  time := time0906
  geometry := ⟨(13203/25000),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0906_valid : cell0906.Valid where
  arc := arc039_valid
  norm := norm0906_valid
  time := time0906_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0907 : CellCertificate := {
  arc := arc041
  norm := norm0907
  time := time0907
  geometry := ⟨(17/32),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0907_valid : cell0907.Valid where
  arc := arc041_valid
  norm := norm0907_valid
  time := time0907_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0908 : CellCertificate := {
  arc := arc043
  norm := norm0908
  time := time0908
  geometry := ⟨(53437/100000),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0908_valid : cell0908.Valid where
  arc := arc043_valid
  norm := norm0908_valid
  time := time0908_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0909 : CellCertificate := {
  arc := arc045
  norm := norm0909
  time := time0909
  geometry := ⟨(43/80),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0909_valid : cell0909.Valid where
  arc := arc045_valid
  norm := norm0909_valid
  time := time0909_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch089
import all Strichartz.RadialEndpoint30NormBatch089
public import Strichartz.RadialAssembly30TimeBatch089
import all Strichartz.RadialAssembly30TimeBatch089

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0890 : CellCertificate := {
  arc := arc017
  norm := norm0890
  time := time0890
  geometry := ⟨(47/100),(85601/125000),(240133/250000),(870159/1000000)⟩
  tangent := ⟨129320,29975,106761⟩
}
theorem cell0890_valid : cell0890.Valid where
  arc := arc017_valid
  norm := norm0890_valid
  time := time0890_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0891 : CellCertificate := {
  arc := arc019
  norm := norm0891
  time := time0891
  geometry := ⟨(19/40),(85601/125000),(240133/250000),(870159/1000000)⟩
  tangent := ⟨129320,29975,106761⟩
}
theorem cell0891_valid : cell0891.Valid where
  arc := arc019_valid
  norm := norm0891_valid
  time := time0891_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0892 : CellCertificate := {
  arc := arc020
  norm := norm0892
  time := time0892
  geometry := ⟨(12/25),(85601/125000),(240133/250000),(870159/1000000)⟩
  tangent := ⟨129320,29975,106761⟩
}
theorem cell0892_valid : cell0892.Valid where
  arc := arc020_valid
  norm := norm0892_valid
  time := time0892_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0893 : CellCertificate := {
  arc := arc021
  norm := norm0893
  time := time0893
  geometry := ⟨(97/200),(85601/125000),(240133/250000),(870159/1000000)⟩
  tangent := ⟨129320,29975,106761⟩
}
theorem cell0893_valid : cell0893.Valid where
  arc := arc021_valid
  norm := norm0893_valid
  time := time0893_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0894 : CellCertificate := {
  arc := arc022
  norm := norm0894
  time := time0894
  geometry := ⟨(49/100),(85601/125000),(240133/250000),(870159/1000000)⟩
  tangent := ⟨129320,29975,106761⟩
}
theorem cell0894_valid : cell0894.Valid where
  arc := arc022_valid
  norm := norm0894_valid
  time := time0894_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0895 : CellCertificate := {
  arc := arc023
  norm := norm0895
  time := time0895
  geometry := ⟨(99/200),(85601/125000),(240133/250000),(870159/1000000)⟩
  tangent := ⟨129320,29975,106761⟩
}
theorem cell0895_valid : cell0895.Valid where
  arc := arc023_valid
  norm := norm0895_valid
  time := time0895_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0896 : CellCertificate := {
  arc := arc025
  norm := norm0896
  time := time0896
  geometry := ⟨(199/400),(85601/125000),(240133/250000),(870159/1000000)⟩
  tangent := ⟨129320,29975,106761⟩
}
theorem cell0896_valid : cell0896.Valid where
  arc := arc025_valid
  norm := norm0896_valid
  time := time0896_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0897 : CellCertificate := {
  arc := arc026
  norm := norm0897
  time := time0897
  geometry := ⟨(1/2),(85601/125000),(240133/250000),(870159/1000000)⟩
  tangent := ⟨129320,29975,106761⟩
}
theorem cell0897_valid : cell0897.Valid where
  arc := arc026_valid
  norm := norm0897_valid
  time := time0897_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0898 : CellCertificate := {
  arc := arc027
  norm := norm0898
  time := time0898
  geometry := ⟨(6289/12500),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0898_valid : cell0898.Valid where
  arc := arc027_valid
  norm := norm0898_valid
  time := time0898_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0899 : CellCertificate := {
  arc := arc029
  norm := norm0899
  time := time0899
  geometry := ⟨(81/160),(743291/1000000),(480277/500000),(861439/1000000)⟩
  tangent := ⟨129708,30163,106553⟩
}
theorem cell0899_valid : cell0899.Valid where
  arc := arc029_valid
  norm := norm0899_valid
  time := time0899_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

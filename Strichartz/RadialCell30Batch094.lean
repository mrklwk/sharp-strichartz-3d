module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch094
import all Strichartz.RadialEndpoint30NormBatch094
public import Strichartz.RadialAssembly30TimeBatch094
import all Strichartz.RadialAssembly30TimeBatch094

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0940 : CellCertificate := {
  arc := arc012
  norm := norm0940
  time := time0940
  geometry := ⟨(179/400),(563647/1000000),(479477/500000),(218879/250000)⟩
  tangent := ⟨125873,28312,108667⟩
}
theorem cell0940_valid : cell0940.Valid where
  arc := arc012_valid
  norm := norm0940_valid
  time := time0940_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0941 : CellCertificate := {
  arc := arc014
  norm := norm0941
  time := time0941
  geometry := ⟨(23/50),(563647/1000000),(479477/500000),(218879/250000)⟩
  tangent := ⟨125873,28312,108667⟩
}
theorem cell0941_valid : cell0941.Valid where
  arc := arc014_valid
  norm := norm0941_valid
  time := time0941_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0942 : CellCertificate := {
  arc := arc017
  norm := norm0942
  time := time0942
  geometry := ⟨(47/100),(686591/1000000),(96061/100000),(217789/250000)⟩
  tangent := ⟨131665,31121,105510⟩
}
theorem cell0942_valid : cell0942.Valid where
  arc := arc017_valid
  norm := norm0942_valid
  time := time0942_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0943 : CellCertificate := {
  arc := arc019
  norm := norm0943
  time := time0943
  geometry := ⟨(19/40),(686591/1000000),(96061/100000),(217789/250000)⟩
  tangent := ⟨131665,31121,105510⟩
}
theorem cell0943_valid : cell0943.Valid where
  arc := arc019_valid
  norm := norm0943_valid
  time := time0943_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0944 : CellCertificate := {
  arc := arc020
  norm := norm0944
  time := time0944
  geometry := ⟨(12/25),(686591/1000000),(96061/100000),(217789/250000)⟩
  tangent := ⟨131665,31121,105510⟩
}
theorem cell0944_valid : cell0944.Valid where
  arc := arc020_valid
  norm := norm0944_valid
  time := time0944_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0945 : CellCertificate := {
  arc := arc021
  norm := norm0945
  time := time0945
  geometry := ⟨(97/200),(686591/1000000),(96061/100000),(217789/250000)⟩
  tangent := ⟨131665,31121,105510⟩
}
theorem cell0945_valid : cell0945.Valid where
  arc := arc021_valid
  norm := norm0945_valid
  time := time0945_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0946 : CellCertificate := {
  arc := arc022
  norm := norm0946
  time := time0946
  geometry := ⟨(49/100),(686591/1000000),(96061/100000),(217789/250000)⟩
  tangent := ⟨131665,31121,105510⟩
}
theorem cell0946_valid : cell0946.Valid where
  arc := arc022_valid
  norm := norm0946_valid
  time := time0946_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0947 : CellCertificate := {
  arc := arc023
  norm := norm0947
  time := time0947
  geometry := ⟨(99/200),(686591/1000000),(96061/100000),(217789/250000)⟩
  tangent := ⟨131665,31121,105510⟩
}
theorem cell0947_valid : cell0947.Valid where
  arc := arc023_valid
  norm := norm0947_valid
  time := time0947_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0948 : CellCertificate := {
  arc := arc025
  norm := norm0948
  time := time0948
  geometry := ⟨(199/400),(686591/1000000),(96061/100000),(217789/250000)⟩
  tangent := ⟨131665,31121,105510⟩
}
theorem cell0948_valid : cell0948.Valid where
  arc := arc025_valid
  norm := norm0948_valid
  time := time0948_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0949 : CellCertificate := {
  arc := arc026
  norm := norm0949
  time := time0949
  geometry := ⟨(1/2),(686591/1000000),(96061/100000),(217789/250000)⟩
  tangent := ⟨131665,31121,105510⟩
}
theorem cell0949_valid : cell0949.Valid where
  arc := arc026_valid
  norm := norm0949_valid
  time := time0949_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

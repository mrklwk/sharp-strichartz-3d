module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch080
import all Strichartz.RadialEndpoint30NormBatch080
public import Strichartz.RadialAssembly30TimeBatch080
import all Strichartz.RadialAssembly30TimeBatch080

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0800 : CellCertificate := {
  arc := arc038
  norm := norm0800
  time := time0800
  geometry := ⟨(21/40),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0800_valid : cell0800.Valid where
  arc := arc038_valid
  norm := norm0800_valid
  time := time0800_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0801 : CellCertificate := {
  arc := arc039
  norm := norm0801
  time := time0801
  geometry := ⟨(13203/25000),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0801_valid : cell0801.Valid where
  arc := arc039_valid
  norm := norm0801_valid
  time := time0801_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0802 : CellCertificate := {
  arc := arc041
  norm := norm0802
  time := time0802
  geometry := ⟨(17/32),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0802_valid : cell0802.Valid where
  arc := arc041_valid
  norm := norm0802_valid
  time := time0802_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0803 : CellCertificate := {
  arc := arc043
  norm := norm0803
  time := time0803
  geometry := ⟨(53437/100000),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0803_valid : cell0803.Valid where
  arc := arc043_valid
  norm := norm0803_valid
  time := time0803_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0804 : CellCertificate := {
  arc := arc045
  norm := norm0804
  time := time0804
  geometry := ⟨(43/80),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0804_valid : cell0804.Valid where
  arc := arc045_valid
  norm := norm0804_valid
  time := time0804_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0805 : CellCertificate := {
  arc := arc047
  norm := norm0805
  time := time0805
  geometry := ⟨(27031/50000),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0805_valid : cell0805.Valid where
  arc := arc047_valid
  norm := norm0805_valid
  time := time0805_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0806 : CellCertificate := {
  arc := arc049
  norm := norm0806
  time := time0806
  geometry := ⟨(27109/50000),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0806_valid : cell0806.Valid where
  arc := arc049_valid
  norm := norm0806_valid
  time := time0806_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0807 : CellCertificate := {
  arc := arc051
  norm := norm0807
  time := time0807
  geometry := ⟨(87/160),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0807_valid : cell0807.Valid where
  arc := arc051_valid
  norm := norm0807_valid
  time := time0807_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0808 : CellCertificate := {
  arc := arc053
  norm := norm0808
  time := time0808
  geometry := ⟨(54531/100000),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0808_valid : cell0808.Valid where
  arc := arc053_valid
  norm := norm0808_valid
  time := time0808_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0809 : CellCertificate := {
  arc := arc055
  norm := norm0809
  time := time0809
  geometry := ⟨(54687/100000),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0809_valid : cell0809.Valid where
  arc := arc055_valid
  norm := norm0809_valid
  time := time0809_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

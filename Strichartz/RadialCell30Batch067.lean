module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch067
import all Strichartz.RadialEndpoint30NormBatch067
public import Strichartz.RadialAssembly30TimeBatch067
import all Strichartz.RadialAssembly30TimeBatch067

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0670 : CellCertificate := {
  arc := arc104
  norm := norm0670
  time := time0670
  geometry := ⟨(17/25),(801019/1000000),(238309/250000),(105741/125000)⟩
  tangent := ⟨114986,23271,115234⟩
}
theorem cell0670_valid : cell0670.Valid where
  arc := arc104_valid
  norm := norm0670_valid
  time := time0670_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0671 : CellCertificate := {
  arc := arc105
  norm := norm0671
  time := time0671
  geometry := ⟨(37/50),(52953/62500),(472139/500000),(52743/62500)⟩
  tangent := ⟨113247,22499,116368⟩
}
theorem cell0671_valid : cell0671.Valid where
  arc := arc105_valid
  norm := norm0671_valid
  time := time0671_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0672 : CellCertificate := {
  arc := arc106
  norm := norm0672
  time := time0672
  geometry := ⟨(4/5),(52953/62500),(472139/500000),(52743/62500)⟩
  tangent := ⟨113247,22499,116368⟩
}
theorem cell0672_valid : cell0672.Valid where
  arc := arc106_valid
  norm := norm0672_valid
  time := time0672_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0673 : CellCertificate := {
  arc := arc107
  norm := norm0673
  time := time0673
  geometry := ⟨1,(69/100),(116269/125000),(53027/62500)⟩
  tangent := ⟨113246,22498,116370⟩
}
theorem cell0673_valid : cell0673.Valid where
  arc := arc107_valid
  norm := norm0673_valid
  time := time0673_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0674 : CellCertificate := {
  arc := arc000
  norm := norm0674
  time := time0674
  geometry := ⟨(41/100),(550151/1000000),(952441/1000000),(860257/1000000)⟩
  tangent := ⟨104880,18924,122208⟩
}
theorem cell0674_valid : cell0674.Valid where
  arc := arc000_valid
  norm := norm0674_valid
  time := time0674_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0675 : CellCertificate := {
  arc := arc009
  norm := norm0675
  time := time0675
  geometry := ⟨(87/200),(276331/500000),(191311/200000),(174809/200000)⟩
  tangent := ⟨113247,22499,116368⟩
}
theorem cell0675_valid : cell0675.Valid where
  arc := arc009_valid
  norm := norm0675_valid
  time := time0675_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0676 : CellCertificate := {
  arc := arc012
  norm := norm0676
  time := time0676
  geometry := ⟨(179/400),(276331/500000),(191311/200000),(174809/200000)⟩
  tangent := ⟨113247,22499,116368⟩
}
theorem cell0676_valid : cell0676.Valid where
  arc := arc012_valid
  norm := norm0676_valid
  time := time0676_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0677 : CellCertificate := {
  arc := arc014
  norm := norm0677
  time := time0677
  geometry := ⟨(23/50),(276331/500000),(191311/200000),(174809/200000)⟩
  tangent := ⟨113247,22499,116368⟩
}
theorem cell0677_valid : cell0677.Valid where
  arc := arc014_valid
  norm := norm0677_valid
  time := time0677_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0678 : CellCertificate := {
  arc := arc017
  norm := norm0678
  time := time0678
  geometry := ⟨(47/100),(67671/100000),(480081/500000),(866591/1000000)⟩
  tangent := ⟨116722,24052,114126⟩
}
theorem cell0678_valid : cell0678.Valid where
  arc := arc017_valid
  norm := norm0678_valid
  time := time0678_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0679 : CellCertificate := {
  arc := arc019
  norm := norm0679
  time := time0679
  geometry := ⟨(12/25),(67671/100000),(480081/500000),(866591/1000000)⟩
  tangent := ⟨116722,24052,114126⟩
}
theorem cell0679_valid : cell0679.Valid where
  arc := arc019_valid
  norm := norm0679_valid
  time := time0679_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

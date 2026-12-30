module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch073
import all Strichartz.RadialEndpoint30NormBatch073
public import Strichartz.RadialAssembly30TimeBatch073
import all Strichartz.RadialAssembly30TimeBatch073

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0730 : CellCertificate := {
  arc := arc009
  norm := norm0730
  time := time0730
  geometry := ⟨(87/200),(277441/500000),(9569/10000),(8747/10000)⟩
  tangent := ⟨114986,23271,115234⟩
}
theorem cell0730_valid : cell0730.Valid where
  arc := arc009_valid
  norm := norm0730_valid
  time := time0730_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0731 : CellCertificate := {
  arc := arc012
  norm := norm0731
  time := time0731
  geometry := ⟨(179/400),(277441/500000),(9569/10000),(8747/10000)⟩
  tangent := ⟨114986,23271,115234⟩
}
theorem cell0731_valid : cell0731.Valid where
  arc := arc012_valid
  norm := norm0731_valid
  time := time0731_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0732 : CellCertificate := {
  arc := arc014
  norm := norm0732
  time := time0732
  geometry := ⟨(23/50),(277441/500000),(9569/10000),(8747/10000)⟩
  tangent := ⟨114986,23271,115234⟩
}
theorem cell0732_valid : cell0732.Valid where
  arc := arc014_valid
  norm := norm0732_valid
  time := time0732_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0733 : CellCertificate := {
  arc := arc017
  norm := norm0733
  time := time0733
  geometry := ⟨(47/100),(169649/250000),(960249/1000000),(867391/1000000)⟩
  tangent := ⟨120336,25706,111897⟩
}
theorem cell0733_valid : cell0733.Valid where
  arc := arc017_valid
  norm := norm0733_valid
  time := time0733_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0734 : CellCertificate := {
  arc := arc019
  norm := norm0734
  time := time0734
  geometry := ⟨(12/25),(169649/250000),(960249/1000000),(867391/1000000)⟩
  tangent := ⟨120336,25706,111897⟩
}
theorem cell0734_valid : cell0734.Valid where
  arc := arc019_valid
  norm := norm0734_valid
  time := time0734_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0735 : CellCertificate := {
  arc := arc021
  norm := norm0735
  time := time0735
  geometry := ⟨(97/200),(169649/250000),(960249/1000000),(867391/1000000)⟩
  tangent := ⟨120336,25706,111897⟩
}
theorem cell0735_valid : cell0735.Valid where
  arc := arc021_valid
  norm := norm0735_valid
  time := time0735_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0736 : CellCertificate := {
  arc := arc022
  norm := norm0736
  time := time0736
  geometry := ⟨(49/100),(169649/250000),(960249/1000000),(867391/1000000)⟩
  tangent := ⟨120336,25706,111897⟩
}
theorem cell0736_valid : cell0736.Valid where
  arc := arc022_valid
  norm := norm0736_valid
  time := time0736_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0737 : CellCertificate := {
  arc := arc023
  norm := norm0737
  time := time0737
  geometry := ⟨(99/200),(169649/250000),(960249/1000000),(867391/1000000)⟩
  tangent := ⟨120336,25706,111897⟩
}
theorem cell0737_valid : cell0737.Valid where
  arc := arc023_valid
  norm := norm0737_valid
  time := time0737_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0738 : CellCertificate := {
  arc := arc025
  norm := norm0738
  time := time0738
  geometry := ⟨(199/400),(169649/250000),(960249/1000000),(867391/1000000)⟩
  tangent := ⟨120336,25706,111897⟩
}
theorem cell0738_valid : cell0738.Valid where
  arc := arc025_valid
  norm := norm0738_valid
  time := time0738_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0739 : CellCertificate := {
  arc := arc026
  norm := norm0739
  time := time0739
  geometry := ⟨(1/2),(169649/250000),(960249/1000000),(867391/1000000)⟩
  tangent := ⟨120336,25706,111897⟩
}
theorem cell0739_valid : cell0739.Valid where
  arc := arc026_valid
  norm := norm0739_valid
  time := time0739_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

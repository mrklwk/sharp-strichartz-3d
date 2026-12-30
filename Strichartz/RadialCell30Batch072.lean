module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch072
import all Strichartz.RadialEndpoint30NormBatch072
public import Strichartz.RadialAssembly30TimeBatch072
import all Strichartz.RadialAssembly30TimeBatch072

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0720 : CellCertificate := {
  arc := arc097
  norm := norm0720
  time := time0720
  geometry := ⟨(61/100),(801581/1000000),(190647/200000),(211731/250000)⟩
  tangent := ⟨116746,24063,114110⟩
}
theorem cell0720_valid : cell0720.Valid where
  arc := arc097_valid
  norm := norm0720_valid
  time := time0720_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0721 : CellCertificate := {
  arc := arc098
  norm := norm0721
  time := time0721
  geometry := ⟨(31/50),(801581/1000000),(190647/200000),(211731/250000)⟩
  tangent := ⟨116746,24063,114110⟩
}
theorem cell0721_valid : cell0721.Valid where
  arc := arc098_valid
  norm := norm0721_valid
  time := time0721_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0722 : CellCertificate := {
  arc := arc100
  norm := norm0722
  time := time0722
  geometry := ⟨(63/100),(801581/1000000),(190647/200000),(211731/250000)⟩
  tangent := ⟨116746,24063,114110⟩
}
theorem cell0722_valid : cell0722.Valid where
  arc := arc100_valid
  norm := norm0722_valid
  time := time0722_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0723 : CellCertificate := {
  arc := arc101
  norm := norm0723
  time := time0723
  geometry := ⟨(16/25),(801581/1000000),(190647/200000),(211731/250000)⟩
  tangent := ⟨116746,24063,114110⟩
}
theorem cell0723_valid : cell0723.Valid where
  arc := arc101_valid
  norm := norm0723_valid
  time := time0723_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0724 : CellCertificate := {
  arc := arc102
  norm := norm0724
  time := time0724
  geometry := ⟨(33/50),(801581/1000000),(190647/200000),(211731/250000)⟩
  tangent := ⟨116746,24063,114110⟩
}
theorem cell0724_valid : cell0724.Valid where
  arc := arc102_valid
  norm := norm0724_valid
  time := time0724_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0725 : CellCertificate := {
  arc := arc104
  norm := norm0725
  time := time0725
  geometry := ⟨(17/25),(801581/1000000),(190647/200000),(211731/250000)⟩
  tangent := ⟨116746,24063,114110⟩
}
theorem cell0725_valid : cell0725.Valid where
  arc := arc104_valid
  norm := norm0725_valid
  time := time0725_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0726 : CellCertificate := {
  arc := arc105
  norm := norm0726
  time := time0726
  geometry := ⟨(37/50),(848197/1000000),(944341/1000000),(845039/1000000)⟩
  tangent := ⟨116732,24056,114121⟩
}
theorem cell0726_valid : cell0726.Valid where
  arc := arc105_valid
  norm := norm0726_valid
  time := time0726_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0727 : CellCertificate := {
  arc := arc106
  norm := norm0727
  time := time0727
  geometry := ⟨(4/5),(848197/1000000),(944341/1000000),(845039/1000000)⟩
  tangent := ⟨116732,24056,114121⟩
}
theorem cell0727_valid : cell0727.Valid where
  arc := arc106_valid
  norm := norm0727_valid
  time := time0727_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0728 : CellCertificate := {
  arc := arc107
  norm := norm0728
  time := time0728
  geometry := ⟨1,(69/100),(930143/1000000),(169909/200000)⟩
  tangent := ⟨115136,23339,115135⟩
}
theorem cell0728_valid : cell0728.Valid where
  arc := arc107_valid
  norm := norm0728_valid
  time := time0728_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0729 : CellCertificate := {
  arc := arc000
  norm := norm0729
  time := time0729
  geometry := ⟨(41/100),(271457/500000),(19117/20000),(428313/500000)⟩
  tangent := ⟨104881,18925,122206⟩
}
theorem cell0729_valid : cell0729.Valid where
  arc := arc000_valid
  norm := norm0729_valid
  time := time0729_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

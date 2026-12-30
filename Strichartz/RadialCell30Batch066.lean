module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch066
import all Strichartz.RadialEndpoint30NormBatch066
public import Strichartz.RadialAssembly30TimeBatch066
import all Strichartz.RadialAssembly30TimeBatch066

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0660 : CellCertificate := {
  arc := arc091
  norm := norm0660
  time := time0660
  geometry := ⟨(29531/50000),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0660_valid : cell0660.Valid where
  arc := arc091_valid
  norm := norm0660_valid
  time := time0660_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0661 : CellCertificate := {
  arc := arc092
  norm := norm0661
  time := time0661
  geometry := ⟨(19/32),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0661_valid : cell0661.Valid where
  arc := arc092_valid
  norm := norm0661_valid
  time := time0661_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0662 : CellCertificate := {
  arc := arc093
  norm := norm0662
  time := time0662
  geometry := ⟨(59687/100000),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0662_valid : cell0662.Valid where
  arc := arc093_valid
  norm := norm0662_valid
  time := time0662_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0663 : CellCertificate := {
  arc := arc094
  norm := norm0663
  time := time0663
  geometry := ⟨(3/5),(192269/250000),(239479/250000),(106297/125000)⟩
  tangent := ⟨115010,23282,115218⟩
}
theorem cell0663_valid : cell0663.Valid where
  arc := arc094_valid
  norm := norm0663_valid
  time := time0663_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0664 : CellCertificate := {
  arc := arc095
  norm := norm0664
  time := time0664
  geometry := ⟨(121/200),(801019/1000000),(238309/250000),(105741/125000)⟩
  tangent := ⟨114986,23271,115234⟩
}
theorem cell0664_valid : cell0664.Valid where
  arc := arc095_valid
  norm := norm0664_valid
  time := time0664_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0665 : CellCertificate := {
  arc := arc097
  norm := norm0665
  time := time0665
  geometry := ⟨(61/100),(801019/1000000),(238309/250000),(105741/125000)⟩
  tangent := ⟨114986,23271,115234⟩
}
theorem cell0665_valid : cell0665.Valid where
  arc := arc097_valid
  norm := norm0665_valid
  time := time0665_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0666 : CellCertificate := {
  arc := arc098
  norm := norm0666
  time := time0666
  geometry := ⟨(31/50),(801019/1000000),(238309/250000),(105741/125000)⟩
  tangent := ⟨114986,23271,115234⟩
}
theorem cell0666_valid : cell0666.Valid where
  arc := arc098_valid
  norm := norm0666_valid
  time := time0666_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0667 : CellCertificate := {
  arc := arc100
  norm := norm0667
  time := time0667
  geometry := ⟨(63/100),(801019/1000000),(238309/250000),(105741/125000)⟩
  tangent := ⟨114986,23271,115234⟩
}
theorem cell0667_valid : cell0667.Valid where
  arc := arc100_valid
  norm := norm0667_valid
  time := time0667_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0668 : CellCertificate := {
  arc := arc101
  norm := norm0668
  time := time0668
  geometry := ⟨(16/25),(801019/1000000),(238309/250000),(105741/125000)⟩
  tangent := ⟨114986,23271,115234⟩
}
theorem cell0668_valid : cell0668.Valid where
  arc := arc101_valid
  norm := norm0668_valid
  time := time0668_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0669 : CellCertificate := {
  arc := arc102
  norm := norm0669
  time := time0669
  geometry := ⟨(33/50),(801019/1000000),(238309/250000),(105741/125000)⟩
  tangent := ⟨114986,23271,115234⟩
}
theorem cell0669_valid : cell0669.Valid where
  arc := arc102_valid
  norm := norm0669_valid
  time := time0669_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

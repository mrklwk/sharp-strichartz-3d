module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch088
import all Strichartz.RadialEndpoint30NormBatch088
public import Strichartz.RadialAssembly30TimeBatch088
import all Strichartz.RadialAssembly30TimeBatch088

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0880 : CellCertificate := {
  arc := arc102
  norm := norm0880
  time := time0880
  geometry := ⟨(33/50),(804553/1000000),(953291/1000000),(212579/250000)⟩
  tangent := ⟨125902,28325,108652⟩
}
theorem cell0880_valid : cell0880.Valid where
  arc := arc102_valid
  norm := norm0880_valid
  time := time0880_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0881 : CellCertificate := {
  arc := arc104
  norm := norm0881
  time := time0881
  geometry := ⟨(17/25),(804553/1000000),(953291/1000000),(212579/250000)⟩
  tangent := ⟨125902,28325,108652⟩
}
theorem cell0881_valid : cell0881.Valid where
  arc := arc104_valid
  norm := norm0881_valid
  time := time0881_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0882 : CellCertificate := {
  arc := arc105
  norm := norm0882
  time := time0882
  geometry := ⟨(37/50),(850273/1000000),(944299/1000000),(169717/200000)⟩
  tangent := ⟨125895,28322,108656⟩
}
theorem cell0882_valid : cell0882.Valid where
  arc := arc105_valid
  norm := norm0882_valid
  time := time0882_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0883 : CellCertificate := {
  arc := arc106
  norm := norm0883
  time := time0883
  geometry := ⟨(4/5),(850273/1000000),(944299/1000000),(169717/200000)⟩
  tangent := ⟨125895,28322,108656⟩
}
theorem cell0883_valid : cell0883.Valid where
  arc := arc106_valid
  norm := norm0883_valid
  time := time0883_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0884 : CellCertificate := {
  arc := arc107
  norm := norm0884
  time := time0884
  geometry := ⟨1,(69/100),(186027/200000),(426541/500000)⟩
  tangent := ⟨124024,27432,109723⟩
}
theorem cell0884_valid : cell0884.Valid where
  arc := arc107_valid
  norm := norm0884_valid
  time := time0884_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0885 : CellCertificate := {
  arc := arc000
  norm := norm0885
  time := time0885
  geometry := ⟨(41/200),(65863/125000),(963219/1000000),(170051/200000)⟩
  tangent := ⟨108155,20294,119844⟩
}
theorem cell0885_valid : cell0885.Valid where
  arc := arc000_valid
  norm := norm0885_valid
  time := time0885_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0886 : CellCertificate := {
  arc := arc004
  norm := norm0886
  time := time0886
  geometry := ⟨(41/100),(65863/125000),(963219/1000000),(170051/200000)⟩
  tangent := ⟨108155,20294,119844⟩
}
theorem cell0886_valid : cell0886.Valid where
  arc := arc004_valid
  norm := norm0886_valid
  time := time0886_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0887 : CellCertificate := {
  arc := arc009
  norm := norm0887
  time := time0887
  geometry := ⟨(87/200),(561313/1000000),(479127/500000),(437853/500000)⟩
  tangent := ⟨122166,26558,110805⟩
}
theorem cell0887_valid : cell0887.Valid where
  arc := arc009_valid
  norm := norm0887_valid
  time := time0887_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0888 : CellCertificate := {
  arc := arc012
  norm := norm0888
  time := time0888
  geometry := ⟨(179/400),(561313/1000000),(479127/500000),(437853/500000)⟩
  tangent := ⟨122166,26558,110805⟩
}
theorem cell0888_valid : cell0888.Valid where
  arc := arc012_valid
  norm := norm0888_valid
  time := time0888_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0889 : CellCertificate := {
  arc := arc014
  norm := norm0889
  time := time0889
  geometry := ⟨(23/50),(561313/1000000),(479127/500000),(437853/500000)⟩
  tangent := ⟨122166,26558,110805⟩
}
theorem cell0889_valid : cell0889.Valid where
  arc := arc014_valid
  norm := norm0889_valid
  time := time0889_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

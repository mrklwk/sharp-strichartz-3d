module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch009
import all Strichartz.RadialEndpoint30NormBatch009
public import Strichartz.RadialAssembly30TimeBatch009
import all Strichartz.RadialAssembly30TimeBatch009

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0090 : CellCertificate := {
  arc := arc017
  norm := norm0090
  time := time0090
  geometry := ⟨(1/2),(544331/1000000),(239619/250000),(852829/1000000)⟩
  tangent := ⟨100111,17001,125847⟩
}
theorem cell0090_valid : cell0090.Valid where
  arc := arc017_valid
  norm := norm0090_valid
  time := time0090_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0091 : CellCertificate := {
  arc := arc027
  norm := norm0091
  time := time0091
  geometry := ⟨(11/20),(666941/1000000),(481799/500000),(836483/1000000)⟩
  tangent := ⟨100101,16997,125855⟩
}
theorem cell0091_valid : cell0091.Valid where
  arc := arc027_valid
  norm := norm0091_valid
  time := time0091_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0092 : CellCertificate := {
  arc := arc069
  norm := norm0092
  time := time0092
  geometry := ⟨(3/5),(144133/200000),(962759/1000000),(8273/10000)⟩
  tangent := ⟨100106,16999,125851⟩
}
theorem cell0092_valid : cell0092.Valid where
  arc := arc069_valid
  norm := norm0092_valid
  time := time0092_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0093 : CellCertificate := {
  arc := arc095
  norm := norm0093
  time := time0093
  geometry := ⟨(17/25),(760543/1000000),(9591/10000),(205239/250000)⟩
  tangent := ⟨100101,16997,125855⟩
}
theorem cell0093_valid : cell0093.Valid where
  arc := arc095_valid
  norm := norm0093_valid
  time := time0093_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0094 : CellCertificate := {
  arc := arc105
  norm := norm0094
  time := time0094
  geometry := ⟨(4/5),(815119/1000000),(951287/1000000),(408439/500000)⟩
  tangent := ⟨100107,16999,125851⟩
}
theorem cell0094_valid : cell0094.Valid where
  arc := arc105_valid
  norm := norm0094_valid
  time := time0094_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0095 : CellCertificate := {
  arc := arc107
  norm := norm0095
  time := time0095
  geometry := ⟨1,(17369/25000),(2933/3125),(819841/1000000)⟩
  tangent := ⟨100108,16999,125852⟩
}
theorem cell0095_valid : cell0095.Valid where
  arc := arc107_valid
  norm := norm0095_valid
  time := time0095_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0096 : CellCertificate := {
  arc := arc000
  norm := norm0096
  time := time0096
  geometry := ⟨(41/100),(288843/500000),(750339/1000000),(823601/1000000)⟩
  tangent := ⟨267000,103628,64101⟩
}
theorem cell0096_valid : cell0096.Valid where
  arc := arc000_valid
  norm := norm0096_valid
  time := time0096_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0097 : CellCertificate := {
  arc := arc009
  norm := norm0097
  time := time0097
  geometry := ⟨(23/50),(281839/500000),(35019/40000),(854579/1000000)⟩
  tangent := ⟨100109,17000,125849⟩
}
theorem cell0097_valid : cell0097.Valid where
  arc := arc009_valid
  norm := norm0097_valid
  time := time0097_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0098 : CellCertificate := {
  arc := arc017
  norm := norm0098
  time := time0098
  geometry := ⟨(1/2),(110249/200000),(479329/500000),(426447/500000)⟩
  tangent := ⟨100118,17003,125844⟩
}
theorem cell0098_valid : cell0098.Valid where
  arc := arc017_valid
  norm := norm0098_valid
  time := time0098_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0099 : CellCertificate := {
  arc := arc027
  norm := norm0099
  time := time0099
  geometry := ⟨(11/20),(670749/1000000),(963441/1000000),(836953/1000000)⟩
  tangent := ⟨100091,16993,125863⟩
}
theorem cell0099_valid : cell0099.Valid where
  arc := arc027_valid
  norm := norm0099_valid
  time := time0099_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

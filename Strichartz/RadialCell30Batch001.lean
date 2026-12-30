module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch001
import all Strichartz.RadialEndpoint30NormBatch001
public import Strichartz.RadialAssembly30TimeBatch001
import all Strichartz.RadialAssembly30TimeBatch001

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0010 : CellCertificate := {
  arc := arc017
  norm := norm0010
  time := time0010
  geometry := ⟨(1/2),(15823/31250),(238717/250000),(169771/200000)⟩
  tangent := ⟨93967,14655,130924⟩
}
theorem cell0010_valid : cell0010.Valid where
  arc := arc017_valid
  norm := norm0010_valid
  time := time0010_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0011 : CellCertificate := {
  arc := arc027
  norm := norm0011
  time := time0011
  geometry := ⟨(11/20),(157489/250000),(120639/125000),(104177/125000)⟩
  tangent := ⟨95518,15232,129601⟩
}
theorem cell0011_valid : cell0011.Valid where
  arc := arc027_valid
  norm := norm0011_valid
  time := time0011_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0012 : CellCertificate := {
  arc := arc069
  norm := norm0012
  time := time0012
  geometry := ⟨(3/5),(696167/1000000),(965439/1000000),(821909/1000000)⟩
  tangent := ⟨95524,15235,129593⟩
}
theorem cell0012_valid : cell0012.Valid where
  arc := arc069_valid
  norm := norm0012_valid
  time := time0012_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0013 : CellCertificate := {
  arc := arc095
  norm := norm0013
  time := time0013
  geometry := ⟨(17/25),(74209/100000),(962289/1000000),(407349/500000)⟩
  tangent := ⟨95544,15242,129578⟩
}
theorem cell0013_valid : cell0013.Valid where
  arc := arc095_valid
  norm := norm0013_valid
  time := time0013_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0014 : CellCertificate := {
  arc := arc105
  norm := norm0014
  time := time0014
  geometry := ⟨(4/5),(100121/125000),(5969/6250),(809853/1000000)⟩
  tangent := ⟨96441,15582,128821⟩
}
theorem cell0014_valid : cell0014.Valid where
  arc := arc105_valid
  norm := norm0014_valid
  time := time0014_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0015 : CellCertificate := {
  arc := arc107
  norm := norm0015
  time := time0015
  geometry := ⟨1,(43801/50000),(235743/250000),(10153/12500)⟩
  tangent := ⟨97025,15803,128341⟩
}
theorem cell0015_valid : cell0015.Valid where
  arc := arc107_valid
  norm := norm0015_valid
  time := time0015_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0016 : CellCertificate := {
  arc := arc000
  norm := norm0016
  time := time0016
  geometry := ⟨(41/100),(577637/1000000),(165737/200000),(829043/1000000)⟩
  tangent := ⟨267000,103628,64101⟩
}
theorem cell0016_valid : cell0016.Valid where
  arc := arc000_valid
  norm := norm0016_valid
  time := time0016_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0017 : CellCertificate := {
  arc := arc009
  norm := norm0017
  time := time0017
  geometry := ⟨(23/50),(273527/500000),(899271/1000000),(106763/125000)⟩
  tangent := ⟨95418,15195,129683⟩
}
theorem cell0017_valid : cell0017.Valid where
  arc := arc009_valid
  norm := norm0017_valid
  time := time0017_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0018 : CellCertificate := {
  arc := arc017
  norm := norm0018
  time := time0018
  geometry := ⟨(1/2),(253447/500000),(955411/1000000),(212377/250000)⟩
  tangent := ⟨95499,15225,129616⟩
}
theorem cell0018_valid : cell0018.Valid where
  arc := arc017_valid
  norm := norm0018_valid
  time := time0018_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0019 : CellCertificate := {
  arc := arc027
  norm := norm0019
  time := time0019
  geometry := ⟨(11/20),(63359/100000),(964957/1000000),(833713/1000000)⟩
  tangent := ⟨96003,15416,129188⟩
}
theorem cell0019_valid : cell0019.Valid where
  arc := arc027_valid
  norm := norm0019_valid
  time := time0019_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch081
import all Strichartz.RadialEndpoint30NormBatch081
public import Strichartz.RadialAssembly30TimeBatch081
import all Strichartz.RadialAssembly30TimeBatch081

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0810 : CellCertificate := {
  arc := arc059
  norm := norm0810
  time := time0810
  geometry := ⟨(54843/100000),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0810_valid : cell0810.Valid where
  arc := arc059_valid
  norm := norm0810_valid
  time := time0810_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0811 : CellCertificate := {
  arc := arc063
  norm := norm0811
  time := time0811
  geometry := ⟨(11/20),(74089/100000),(960473/1000000),(53711/62500)⟩
  tangent := ⟨122673,26797,110504⟩
}
theorem cell0811_valid : cell0811.Valid where
  arc := arc063_valid
  norm := norm0811_valid
  time := time0811_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0812 : CellCertificate := {
  arc := arc069
  norm := norm0812
  time := time0812
  geometry := ⟨(13789/25000),(386243/500000),(957957/1000000),(170721/200000)⟩
  tangent := ⟨122170,26560,110803⟩
}
theorem cell0812_valid : cell0812.Valid where
  arc := arc069_valid
  norm := norm0812_valid
  time := time0812_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0813 : CellCertificate := {
  arc := arc073
  norm := norm0813
  time := time0813
  geometry := ⟨(3457/6250),(386243/500000),(957957/1000000),(170721/200000)⟩
  tangent := ⟨122170,26560,110803⟩
}
theorem cell0813_valid : cell0813.Valid where
  arc := arc073_valid
  norm := norm0813_valid
  time := time0813_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0814 : CellCertificate := {
  arc := arc075
  norm := norm0814
  time := time0814
  geometry := ⟨(89/160),(386243/500000),(957957/1000000),(170721/200000)⟩
  tangent := ⟨122170,26560,110803⟩
}
theorem cell0814_valid : cell0814.Valid where
  arc := arc075_valid
  norm := norm0814_valid
  time := time0814_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0815 : CellCertificate := {
  arc := arc078
  norm := norm0815
  time := time0815
  geometry := ⟨(55937/100000),(386243/500000),(957957/1000000),(170721/200000)⟩
  tangent := ⟨122170,26560,110803⟩
}
theorem cell0815_valid : cell0815.Valid where
  arc := arc078_valid
  norm := norm0815_valid
  time := time0815_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0816 : CellCertificate := {
  arc := arc080
  norm := norm0816
  time := time0816
  geometry := ⟨(9/16),(386243/500000),(957957/1000000),(170721/200000)⟩
  tangent := ⟨122170,26560,110803⟩
}
theorem cell0816_valid : cell0816.Valid where
  arc := arc080_valid
  norm := norm0816_valid
  time := time0816_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0817 : CellCertificate := {
  arc := arc082
  norm := norm0817
  time := time0817
  geometry := ⟨(28281/50000),(386243/500000),(957957/1000000),(170721/200000)⟩
  tangent := ⟨122170,26560,110803⟩
}
theorem cell0817_valid : cell0817.Valid where
  arc := arc082_valid
  norm := norm0817_valid
  time := time0817_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0818 : CellCertificate := {
  arc := arc084
  norm := norm0818
  time := time0818
  geometry := ⟨(91/160),(386243/500000),(957957/1000000),(170721/200000)⟩
  tangent := ⟨122170,26560,110803⟩
}
theorem cell0818_valid : cell0818.Valid where
  arc := arc084_valid
  norm := norm0818_valid
  time := time0818_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0819 : CellCertificate := {
  arc := arc085
  norm := norm0819
  time := time0819
  geometry := ⟨(23/40),(386243/500000),(957957/1000000),(170721/200000)⟩
  tangent := ⟨122170,26560,110803⟩
}
theorem cell0819_valid : cell0819.Valid where
  arc := arc085_valid
  norm := norm0819_valid
  time := time0819_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

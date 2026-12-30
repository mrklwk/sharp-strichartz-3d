module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch014
import all Strichartz.RadialEndpoint30NormBatch014
public import Strichartz.RadialAssembly30TimeBatch014
import all Strichartz.RadialAssembly30TimeBatch014

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0140 : CellCertificate := {
  arc := arc069
  norm := norm0140
  time := time0140
  geometry := ⟨(3/5),(91783/125000),(7689/8000),(831131/1000000)⟩
  tangent := ⟨101684,17625,124622⟩
}
theorem cell0140_valid : cell0140.Valid where
  arc := arc069_valid
  norm := norm0140_valid
  time := time0140_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0141 : CellCertificate := {
  arc := arc095
  norm := norm0141
  time := time0141
  geometry := ⟨(17/25),(385589/500000),(957163/1000000),(412623/500000)⟩
  tangent := ⟨101677,17623,124625⟩
}
theorem cell0141_valid : cell0141.Valid where
  arc := arc095_valid
  norm := norm0141_valid
  time := time0141_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0142 : CellCertificate := {
  arc := arc105
  norm := norm0142
  time := time0142
  geometry := ⟨(4/5),(823779/1000000),(29657/31250),(821739/1000000)⟩
  tangent := ⟨101833,17686,124503⟩
}
theorem cell0142_valid : cell0142.Valid where
  arc := arc105_valid
  norm := norm0142_valid
  time := time0142_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0143 : CellCertificate := {
  arc := arc107
  norm := norm0143
  time := time0143
  geometry := ⟨1,(691259/1000000),(58487/62500),(412523/500000)⟩
  tangent := ⟨101805,17674,124527⟩
}
theorem cell0143_valid : cell0143.Valid where
  arc := arc107_valid
  norm := norm0143_valid
  time := time0143_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0144 : CellCertificate := {
  arc := arc000
  norm := norm0144
  time := time0144
  geometry := ⟨(41/100),(2889/5000),(871081/1000000),(104983/125000)⟩
  tangent := ⟨100410,17120,125608⟩
}
theorem cell0144_valid : cell0144.Valid where
  arc := arc000_valid
  norm := norm0144_valid
  time := time0144_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0145 : CellCertificate := {
  arc := arc009
  norm := norm0145
  time := time0145
  geometry := ⟨(23/50),(11183/20000),(110113/125000),(430189/500000)⟩
  tangent := ⟨101700,17632,124607⟩
}
theorem cell0145_valid : cell0145.Valid where
  arc := arc009_valid
  norm := norm0145_valid
  time := time0145_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0146 : CellCertificate := {
  arc := arc017
  norm := norm0146
  time := time0146
  geometry := ⟨(1/2),(14759/25000),(119911/125000),(17073/20000)⟩
  tangent := ⟨101708,17635,124602⟩
}
theorem cell0146_valid : cell0146.Valid where
  arc := arc017_valid
  norm := norm0146_valid
  time := time0146_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0147 : CellCertificate := {
  arc := arc027
  norm := norm0147
  time := time0147
  geometry := ⟨(11/20),(8637/12500),(240593/250000),(52481/62500)⟩
  tangent := ⟨101925,17723,124432⟩
}
theorem cell0147_valid : cell0147.Valid where
  arc := arc027_valid
  norm := norm0147_valid
  time := time0147_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0148 : CellCertificate := {
  arc := arc069
  norm := norm0148
  time := time0148
  geometry := ⟨(3/5),(736457/1000000),(480421/500000),(415913/500000)⟩
  tangent := ⟨101720,17640,124592⟩
}
theorem cell0148_valid : cell0148.Valid where
  arc := arc069_valid
  norm := norm0148_valid
  time := time0148_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0149 : CellCertificate := {
  arc := arc095
  norm := norm0149
  time := time0149
  geometry := ⟨(17/25),(38657/50000),(59801/62500),(165203/200000)⟩
  tangent := ⟨101907,17716,124445⟩
}
theorem cell0149_valid : cell0149.Valid where
  arc := arc095_valid
  norm := norm0149_valid
  time := time0149_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

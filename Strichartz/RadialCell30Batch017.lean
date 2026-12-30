module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch017
import all Strichartz.RadialEndpoint30NormBatch017
public import Strichartz.RadialAssembly30TimeBatch017
import all Strichartz.RadialAssembly30TimeBatch017

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0170 : CellCertificate := {
  arc := arc017
  norm := norm0170
  time := time0170
  geometry := ⟨(1/2),(605023/1000000),(959379/1000000),(854463/1000000)⟩
  tangent := ⟨103264,18263,123413⟩
}
theorem cell0170_valid : cell0170.Valid where
  arc := arc017_valid
  norm := norm0170_valid
  time := time0170_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0171 : CellCertificate := {
  arc := arc027
  norm := norm0171
  time := time0171
  geometry := ⟨(11/20),(698899/1000000),(961849/1000000),(168219/200000)⟩
  tangent := ⟨103267,18264,123412⟩
}
theorem cell0171_valid : cell0171.Valid where
  arc := arc027_valid
  norm := norm0171_valid
  time := time0171_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0172 : CellCertificate := {
  arc := arc069
  norm := norm0172
  time := time0172
  geometry := ⟨(3/5),(370953/500000),(960117/1000000),(83359/100000)⟩
  tangent := ⟨103263,18262,123416⟩
}
theorem cell0172_valid : cell0172.Valid where
  arc := arc069_valid
  norm := norm0172_valid
  time := time0172_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0173 : CellCertificate := {
  arc := arc095
  norm := norm0173
  time := time0173
  geometry := ⟨(17/25),(77709/100000),(95599/100000),(827931/1000000)⟩
  tangent := ⟨103266,18264,123411⟩
}
theorem cell0173_valid : cell0173.Valid where
  arc := arc095_valid
  norm := norm0173_valid
  time := time0173_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0174 : CellCertificate := {
  arc := arc105
  norm := norm0174
  time := time0174
  geometry := ⟨(4/5),(828213/1000000),(236911/250000),(824813/1000000)⟩
  tangent := ⟨103269,18265,123409⟩
}
theorem cell0174_valid : cell0174.Valid where
  arc := arc105_valid
  norm := norm0174_valid
  time := time0174_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0175 : CellCertificate := {
  arc := arc107
  norm := norm0175
  time := time0175
  geometry := ⟨1,(69/100),(934121/1000000),(82831/100000)⟩
  tangent := ⟨103266,18264,123411⟩
}
theorem cell0175_valid : cell0175.Valid where
  arc := arc107_valid
  norm := norm0175_valid
  time := time0175_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0176 : CellCertificate := {
  arc := arc000
  norm := norm0176
  time := time0176
  geometry := ⟨(41/100),(116273/200000),(808087/1000000),(857959/1000000)⟩
  tangent := ⟨101714,17638,124595⟩
}
theorem cell0176_valid : cell0176.Valid where
  arc := arc000_valid
  norm := norm0176_valid
  time := time0176_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0177 : CellCertificate := {
  arc := arc009
  norm := norm0177
  time := time0177
  geometry := ⟨(23/50),(111263/200000),(449271/500000),(866377/1000000)⟩
  tangent := ⟨103270,18265,123410⟩
}
theorem cell0177_valid : cell0177.Valid where
  arc := arc009_valid
  norm := norm0177_valid
  time := time0177_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0178 : CellCertificate := {
  arc := arc017
  norm := norm0178
  time := time0178
  geometry := ⟨(1/2),(61027/100000),(191873/200000),(213673/250000)⟩
  tangent := ⟨103268,18264,123412⟩
}
theorem cell0178_valid : cell0178.Valid where
  arc := arc017_valid
  norm := norm0178_valid
  time := time0178_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0179 : CellCertificate := {
  arc := arc027
  norm := norm0179
  time := time0179
  geometry := ⟨(11/20),(140341/200000),(961633/1000000),(84167/100000)⟩
  tangent := ⟨103263,18262,123416⟩
}
theorem cell0179_valid : cell0179.Valid where
  arc := arc027_valid
  norm := norm0179_valid
  time := time0179_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch062
import all Strichartz.RadialEndpoint30NormBatch062
public import Strichartz.RadialAssembly30TimeBatch062
import all Strichartz.RadialAssembly30TimeBatch062

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0620 : CellCertificate := {
  arc := arc017
  norm := norm0620
  time := time0620
  geometry := ⟨(47/100),(26969/40000),(15001/15625),(43281/50000)⟩
  tangent := ⟨114980,23268,115239⟩
}
theorem cell0620_valid : cell0620.Valid where
  arc := arc017_valid
  norm := norm0620_valid
  time := time0620_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0621 : CellCertificate := {
  arc := arc019
  norm := norm0621
  time := time0621
  geometry := ⟨(12/25),(26969/40000),(15001/15625),(43281/50000)⟩
  tangent := ⟨114980,23268,115239⟩
}
theorem cell0621_valid : cell0621.Valid where
  arc := arc019_valid
  norm := norm0621_valid
  time := time0621_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0622 : CellCertificate := {
  arc := arc021
  norm := norm0622
  time := time0622
  geometry := ⟨(97/200),(26969/40000),(15001/15625),(43281/50000)⟩
  tangent := ⟨114980,23268,115239⟩
}
theorem cell0622_valid : cell0622.Valid where
  arc := arc021_valid
  norm := norm0622_valid
  time := time0622_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0623 : CellCertificate := {
  arc := arc022
  norm := norm0623
  time := time0623
  geometry := ⟨(49/100),(26969/40000),(15001/15625),(43281/50000)⟩
  tangent := ⟨114980,23268,115239⟩
}
theorem cell0623_valid : cell0623.Valid where
  arc := arc022_valid
  norm := norm0623_valid
  time := time0623_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0624 : CellCertificate := {
  arc := arc023
  norm := norm0624
  time := time0624
  geometry := ⟨(99/200),(26969/40000),(15001/15625),(43281/50000)⟩
  tangent := ⟨114980,23268,115239⟩
}
theorem cell0624_valid : cell0624.Valid where
  arc := arc023_valid
  norm := norm0624_valid
  time := time0624_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0625 : CellCertificate := {
  arc := arc025
  norm := norm0625
  time := time0625
  geometry := ⟨(199/400),(26969/40000),(15001/15625),(43281/50000)⟩
  tangent := ⟨114980,23268,115239⟩
}
theorem cell0625_valid : cell0625.Valid where
  arc := arc025_valid
  norm := norm0625_valid
  time := time0625_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0626 : CellCertificate := {
  arc := arc026
  norm := norm0626
  time := time0626
  geometry := ⟨(1/2),(26969/40000),(15001/15625),(43281/50000)⟩
  tangent := ⟨114980,23268,115239⟩
}
theorem cell0626_valid : cell0626.Valid where
  arc := arc026_valid
  norm := norm0626_valid
  time := time0626_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0627 : CellCertificate := {
  arc := arc027
  norm := norm0627
  time := time0627
  geometry := ⟨(6289/12500),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0627_valid : cell0627.Valid where
  arc := arc027_valid
  norm := norm0627_valid
  time := time0627_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0628 : CellCertificate := {
  arc := arc029
  norm := norm0628
  time := time0628
  geometry := ⟨(81/160),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0628_valid : cell0628.Valid where
  arc := arc029_valid
  norm := norm0628_valid
  time := time0628_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0629 : CellCertificate := {
  arc := arc031
  norm := norm0629
  time := time0629
  geometry := ⟨(50937/100000),(737161/1000000),(960343/1000000),(85639/100000)⟩
  tangent := ⟨114990,23273,115231⟩
}
theorem cell0629_valid : cell0629.Valid where
  arc := arc031_valid
  norm := norm0629_valid
  time := time0629_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

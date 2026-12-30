module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch168
import all Strichartz.RadialEndpoint30NormBatch168
public import Strichartz.RadialAssembly30TimeBatch168
import all Strichartz.RadialAssembly30TimeBatch168

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1680 : CellCertificate := {
  arc := arc012
  norm := norm1680
  time := time1680
  geometry := ⟨(179/400),(642513/1000000),(120269/125000),(175767/200000)⟩
  tangent := ⟨139217,34899,101690⟩
}
theorem cell1680_valid : cell1680.Valid where
  arc := arc012_valid
  norm := norm1680_valid
  time := time1680_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1681 : CellCertificate := {
  arc := arc014
  norm := norm1681
  time := time1681
  geometry := ⟨(23/50),(642513/1000000),(120269/125000),(175767/200000)⟩
  tangent := ⟨139217,34899,101690⟩
}
theorem cell1681_valid : cell1681.Valid where
  arc := arc014_valid
  norm := norm1681_valid
  time := time1681_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1682 : CellCertificate := {
  arc := arc017
  norm := norm1682
  time := time1682
  geometry := ⟨(47/100),(726717/1000000),(239633/250000),(882239/1000000)⟩
  tangent := ⟨143721,37204,99559⟩
}
theorem cell1682_valid : cell1682.Valid where
  arc := arc017_valid
  norm := norm1682_valid
  time := time1682_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1683 : CellCertificate := {
  arc := arc019
  norm := norm1683
  time := time1683
  geometry := ⟨(12/25),(726717/1000000),(239633/250000),(882239/1000000)⟩
  tangent := ⟨143721,37204,99559⟩
}
theorem cell1683_valid : cell1683.Valid where
  arc := arc019_valid
  norm := norm1683_valid
  time := time1683_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1684 : CellCertificate := {
  arc := arc021
  norm := norm1684
  time := time1684
  geometry := ⟨(49/100),(726717/1000000),(239633/250000),(882239/1000000)⟩
  tangent := ⟨143721,37204,99559⟩
}
theorem cell1684_valid : cell1684.Valid where
  arc := arc021_valid
  norm := norm1684_valid
  time := time1684_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1685 : CellCertificate := {
  arc := arc023
  norm := norm1685
  time := time1685
  geometry := ⟨(99/200),(726717/1000000),(239633/250000),(882239/1000000)⟩
  tangent := ⟨143721,37204,99559⟩
}
theorem cell1685_valid : cell1685.Valid where
  arc := arc023_valid
  norm := norm1685_valid
  time := time1685_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1686 : CellCertificate := {
  arc := arc025
  norm := norm1686
  time := time1686
  geometry := ⟨(1/2),(726717/1000000),(239633/250000),(882239/1000000)⟩
  tangent := ⟨143721,37204,99559⟩
}
theorem cell1686_valid : cell1686.Valid where
  arc := arc025_valid
  norm := norm1686_valid
  time := time1686_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1687 : CellCertificate := {
  arc := arc027
  norm := norm1687
  time := time1687
  geometry := ⟨(81/160),(382967/500000),(47717/50000),(220657/250000)⟩
  tangent := ⟨146024,38397,98506⟩
}
theorem cell1687_valid : cell1687.Valid where
  arc := arc027_valid
  norm := norm1687_valid
  time := time1687_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1688 : CellCertificate := {
  arc := arc031
  norm := norm1688
  time := time1688
  geometry := ⟨(41/80),(382967/500000),(47717/50000),(220657/250000)⟩
  tangent := ⟨146024,38397,98506⟩
}
theorem cell1688_valid : cell1688.Valid where
  arc := arc031_valid
  norm := norm1688_valid
  time := time1688_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1689 : CellCertificate := {
  arc := arc035
  norm := norm1689
  time := time1689
  geometry := ⟨(83/160),(382967/500000),(47717/50000),(220657/250000)⟩
  tangent := ⟨146024,38397,98506⟩
}
theorem cell1689_valid : cell1689.Valid where
  arc := arc035_valid
  norm := norm1689_valid
  time := time1689_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

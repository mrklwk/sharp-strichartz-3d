module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch166
import all Strichartz.RadialEndpoint30NormBatch166
public import Strichartz.RadialAssembly30TimeBatch166
import all Strichartz.RadialAssembly30TimeBatch166

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell1660 : CellCertificate := {
  arc := arc037
  norm := norm1660
  time := time1660
  geometry := ⟨(21/40),(382471/500000),(9543/10000),(176343/200000)⟩
  tangent := ⟨144864,37795,99033⟩
}
theorem cell1660_valid : cell1660.Valid where
  arc := arc037_valid
  norm := norm1660_valid
  time := time1660_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1661 : CellCertificate := {
  arc := arc039
  norm := norm1661
  time := time1661
  geometry := ⟨(17/32),(382471/500000),(9543/10000),(176343/200000)⟩
  tangent := ⟨144864,37795,99033⟩
}
theorem cell1661_valid : cell1661.Valid where
  arc := arc039_valid
  norm := norm1661_valid
  time := time1661_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1662 : CellCertificate := {
  arc := arc043
  norm := norm1662
  time := time1662
  geometry := ⟨(43/80),(382471/500000),(9543/10000),(176343/200000)⟩
  tangent := ⟨144864,37795,99033⟩
}
theorem cell1662_valid : cell1662.Valid where
  arc := arc043_valid
  norm := norm1662_valid
  time := time1662_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1663 : CellCertificate := {
  arc := arc047
  norm := norm1663
  time := time1663
  geometry := ⟨(87/160),(382471/500000),(9543/10000),(176343/200000)⟩
  tangent := ⟨144864,37795,99033⟩
}
theorem cell1663_valid : cell1663.Valid where
  arc := arc047_valid
  norm := norm1663_valid
  time := time1663_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1664 : CellCertificate := {
  arc := arc053
  norm := norm1664
  time := time1664
  geometry := ⟨(11/20),(382471/500000),(9543/10000),(176343/200000)⟩
  tangent := ⟨144864,37795,99033⟩
}
theorem cell1664_valid : cell1664.Valid where
  arc := arc053_valid
  norm := norm1664_valid
  time := time1664_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1665 : CellCertificate := {
  arc := arc069
  norm := norm1665
  time := time1665
  geometry := ⟨(9/16),(157637/200000),(38043/40000),(877239/1000000)⟩
  tangent := ⟨145422,38084,98779⟩
}
theorem cell1665_valid : cell1665.Valid where
  arc := arc069_valid
  norm := norm1665_valid
  time := time1665_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1666 : CellCertificate := {
  arc := arc082
  norm := norm1666
  time := time1666
  geometry := ⟨(23/40),(157637/200000),(38043/40000),(877239/1000000)⟩
  tangent := ⟨145422,38084,98779⟩
}
theorem cell1666_valid : cell1666.Valid where
  arc := arc082_valid
  norm := norm1666_valid
  time := time1666_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1667 : CellCertificate := {
  arc := arc087
  norm := norm1667
  time := time1667
  geometry := ⟨(47/80),(157637/200000),(38043/40000),(877239/1000000)⟩
  tangent := ⟨145422,38084,98779⟩
}
theorem cell1667_valid : cell1667.Valid where
  arc := arc087_valid
  norm := norm1667_valid
  time := time1667_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1668 : CellCertificate := {
  arc := arc091
  norm := norm1668
  time := time1668
  geometry := ⟨(3/5),(157637/200000),(38043/40000),(877239/1000000)⟩
  tangent := ⟨145422,38084,98779⟩
}
theorem cell1668_valid : cell1668.Valid where
  arc := arc091_valid
  norm := norm1668_valid
  time := time1668_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell1669 : CellCertificate := {
  arc := arc095
  norm := norm1669
  time := time1669
  geometry := ⟨(31/50),(814581/1000000),(945701/1000000),(699/800)⟩
  tangent := ⟨145437,38092,98772⟩
}
theorem cell1669_valid : cell1669.Valid where
  arc := arc095_valid
  norm := norm1669_valid
  time := time1669_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch232
import all Strichartz.RadialEndpoint30NormBatch232
public import Strichartz.RadialAssembly30TimeBatch232
import all Strichartz.RadialAssembly30TimeBatch232

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2320 : CellCertificate := {
  arc := arc053
  norm := norm2320
  time := time2320
  geometry := ⟨(11/20),(45509/62500),(976731/1000000),(418929/500000)⟩
  tangent := ⟨145667,38211,98669⟩
}
theorem cell2320_valid : cell2320.Valid where
  arc := arc053_valid
  norm := norm2320_valid
  time := time2320_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2321 : CellCertificate := {
  arc := arc069
  norm := norm2321
  time := time2321
  geometry := ⟨(9/16),(757323/1000000),(194619/200000),(104179/125000)⟩
  tangent := ⟨146002,38385,98517⟩
}
theorem cell2321_valid : cell2321.Valid where
  arc := arc069_valid
  norm := norm2321_valid
  time := time2321_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2322 : CellCertificate := {
  arc := arc082
  norm := norm2322
  time := time2322
  geometry := ⟨(23/40),(757323/1000000),(194619/200000),(104179/125000)⟩
  tangent := ⟨146002,38385,98517⟩
}
theorem cell2322_valid : cell2322.Valid where
  arc := arc082_valid
  norm := norm2322_valid
  time := time2322_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2323 : CellCertificate := {
  arc := arc087
  norm := norm2323
  time := time2323
  geometry := ⟨(3/5),(757323/1000000),(194619/200000),(104179/125000)⟩
  tangent := ⟨146002,38385,98517⟩
}
theorem cell2323_valid : cell2323.Valid where
  arc := arc087_valid
  norm := norm2323_valid
  time := time2323_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2324 : CellCertificate := {
  arc := arc095
  norm := norm2324
  time := time2324
  geometry := ⟨(16/25),(399767/500000),(967639/1000000),(103751/125000)⟩
  tangent := ⟨146050,38410,98495⟩
}
theorem cell2324_valid : cell2324.Valid where
  arc := arc095_valid
  norm := norm2324_valid
  time := time2324_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2325 : CellCertificate := {
  arc := arc102
  norm := norm2325
  time := time2325
  geometry := ⟨(17/25),(399767/500000),(967639/1000000),(103751/125000)⟩
  tangent := ⟨146050,38410,98495⟩
}
theorem cell2325_valid : cell2325.Valid where
  arc := arc102_valid
  norm := norm2325_valid
  time := time2325_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2326 : CellCertificate := {
  arc := arc105
  norm := norm2326
  time := time2326
  geometry := ⟨(4/5),(871127/1000000),(19161/20000),(414793/500000)⟩
  tangent := ⟨146587,38689,98254⟩
}
theorem cell2326_valid : cell2326.Valid where
  arc := arc105_valid
  norm := norm2326_valid
  time := time2326_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2327 : CellCertificate := {
  arc := arc107
  norm := norm2327
  time := time2327
  geometry := ⟨1,(69/100),(472119/500000),(208969/250000)⟩
  tangent := ⟨147170,38993,97993⟩
}
theorem cell2327_valid : cell2327.Valid where
  arc := arc107_valid
  norm := norm2327_valid
  time := time2327_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2328 : CellCertificate := {
  arc := arc000
  norm := norm2328
  time := time2328
  geometry := ⟨(41/200),(268377/500000),(194709/200000),(866771/1000000)⟩
  tangent := ⟨140440,35522,101100⟩
}
theorem cell2328_valid : cell2328.Valid where
  arc := arc000_valid
  norm := norm2328_valid
  time := time2328_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2329 : CellCertificate := {
  arc := arc004
  norm := norm2329
  time := time2329
  geometry := ⟨(123/400),(268377/500000),(194709/200000),(866771/1000000)⟩
  tangent := ⟨140440,35522,101100⟩
}
theorem cell2329_valid : cell2329.Valid where
  arc := arc004_valid
  norm := norm2329_valid
  time := time2329_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

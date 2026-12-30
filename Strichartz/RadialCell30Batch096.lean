module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch096
import all Strichartz.RadialEndpoint30NormBatch096
public import Strichartz.RadialAssembly30TimeBatch096
import all Strichartz.RadialAssembly30TimeBatch096

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell0960 : CellCertificate := {
  arc := arc041
  norm := norm0960
  time := time0960
  geometry := ⟨(17/32),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0960_valid : cell0960.Valid where
  arc := arc041_valid
  norm := norm0960_valid
  time := time0960_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0961 : CellCertificate := {
  arc := arc043
  norm := norm0961
  time := time0961
  geometry := ⟨(53437/100000),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0961_valid : cell0961.Valid where
  arc := arc043_valid
  norm := norm0961_valid
  time := time0961_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0962 : CellCertificate := {
  arc := arc045
  norm := norm0962
  time := time0962
  geometry := ⟨(43/80),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0962_valid : cell0962.Valid where
  arc := arc045_valid
  norm := norm0962_valid
  time := time0962_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0963 : CellCertificate := {
  arc := arc047
  norm := norm0963
  time := time0963
  geometry := ⟨(26953/50000),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0963_valid : cell0963.Valid where
  arc := arc047_valid
  norm := norm0963_valid
  time := time0963_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0964 : CellCertificate := {
  arc := arc048
  norm := norm0964
  time := time0964
  geometry := ⟨(27031/50000),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0964_valid : cell0964.Valid where
  arc := arc048_valid
  norm := norm0964_valid
  time := time0964_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0965 : CellCertificate := {
  arc := arc049
  norm := norm0965
  time := time0965
  geometry := ⟨(27109/50000),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0965_valid : cell0965.Valid where
  arc := arc049_valid
  norm := norm0965_valid
  time := time0965_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0966 : CellCertificate := {
  arc := arc051
  norm := norm0966
  time := time0966
  geometry := ⟨(87/160),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0966_valid : cell0966.Valid where
  arc := arc051_valid
  norm := norm0966_valid
  time := time0966_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0967 : CellCertificate := {
  arc := arc053
  norm := norm0967
  time := time0967
  geometry := ⟨(54531/100000),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0967_valid : cell0967.Valid where
  arc := arc053_valid
  norm := norm0967_valid
  time := time0967_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0968 : CellCertificate := {
  arc := arc055
  norm := norm0968
  time := time0968
  geometry := ⟨(54687/100000),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0968_valid : cell0968.Valid where
  arc := arc055_valid
  norm := norm0968_valid
  time := time0968_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell0969 : CellCertificate := {
  arc := arc059
  norm := norm0969
  time := time0969
  geometry := ⟨(54843/100000),(372247/500000),(120077/125000),(215641/250000)⟩
  tangent := ⟨131675,31126,105505⟩
}
theorem cell0969_valid : cell0969.Valid where
  arc := arc059_valid
  norm := norm0969_valid
  time := time0969_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

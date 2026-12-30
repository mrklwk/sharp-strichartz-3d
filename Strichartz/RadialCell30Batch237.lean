module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch237
import all Strichartz.RadialEndpoint30NormBatch237
public import Strichartz.RadialAssembly30TimeBatch237
import all Strichartz.RadialAssembly30TimeBatch237

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2370 : CellCertificate := {
  arc := arc008
  norm := norm2370
  time := time2370
  geometry := ⟨(41/100),(533471/1000000),(976279/1000000),(431231/500000)⟩
  tangent := ⟨139714,35150,101452⟩
}
theorem cell2370_valid : cell2370.Valid where
  arc := arc008_valid
  norm := norm2370_valid
  time := time2370_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2371 : CellCertificate := {
  arc := arc009
  norm := norm2371
  time := time2371
  geometry := ⟨(169/400),(649371/1000000),(983591/1000000),(421579/500000)⟩
  tangent := ⟨143434,37057,99690⟩
}
theorem cell2371_valid : cell2371.Valid where
  arc := arc009_valid
  norm := norm2371_valid
  time := time2371_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2372 : CellCertificate := {
  arc := arc010
  norm := norm2372
  time := time2372
  geometry := ⟨(343/800),(649371/1000000),(983591/1000000),(421579/500000)⟩
  tangent := ⟨143434,37057,99690⟩
}
theorem cell2372_valid : cell2372.Valid where
  arc := arc010_valid
  norm := norm2372_valid
  time := time2372_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2373 : CellCertificate := {
  arc := arc011
  norm := norm2373
  time := time2373
  geometry := ⟨(87/200),(649371/1000000),(983591/1000000),(421579/500000)⟩
  tangent := ⟨143434,37057,99690⟩
}
theorem cell2373_valid : cell2373.Valid where
  arc := arc011_valid
  norm := norm2373_valid
  time := time2373_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2374 : CellCertificate := {
  arc := arc012
  norm := norm2374
  time := time2374
  geometry := ⟨(353/800),(649371/1000000),(983591/1000000),(421579/500000)⟩
  tangent := ⟨143434,37057,99690⟩
}
theorem cell2374_valid : cell2374.Valid where
  arc := arc012_valid
  norm := norm2374_valid
  time := time2374_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2375 : CellCertificate := {
  arc := arc013
  norm := norm2375
  time := time2375
  geometry := ⟨(179/400),(649371/1000000),(983591/1000000),(421579/500000)⟩
  tangent := ⟨143434,37057,99690⟩
}
theorem cell2375_valid : cell2375.Valid where
  arc := arc013_valid
  norm := norm2375_valid
  time := time2375_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2376 : CellCertificate := {
  arc := arc014
  norm := norm2376
  time := time2376
  geometry := ⟨(363/800),(649371/1000000),(983591/1000000),(421579/500000)⟩
  tangent := ⟨143434,37057,99690⟩
}
theorem cell2376_valid : cell2376.Valid where
  arc := arc014_valid
  norm := norm2376_valid
  time := time2376_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2377 : CellCertificate := {
  arc := arc015
  norm := norm2377
  time := time2377
  geometry := ⟨(23/50),(649371/1000000),(983591/1000000),(421579/500000)⟩
  tangent := ⟨143434,37057,99690⟩
}
theorem cell2377_valid : cell2377.Valid where
  arc := arc015_valid
  norm := norm2377_valid
  time := time2377_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2378 : CellCertificate := {
  arc := arc017
  norm := norm2378
  time := time2378
  geometry := ⟨(93/200),(173731/250000),(982583/1000000),(417499/500000)⟩
  tangent := ⟨144284,37495,99299⟩
}
theorem cell2378_valid : cell2378.Valid where
  arc := arc017_valid
  norm := norm2378_valid
  time := time2378_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2379 : CellCertificate := {
  arc := arc018
  norm := norm2379
  time := time2379
  geometry := ⟨(47/100),(173731/250000),(982583/1000000),(417499/500000)⟩
  tangent := ⟨144284,37495,99299⟩
}
theorem cell2379_valid : cell2379.Valid where
  arc := arc018_valid
  norm := norm2379_valid
  time := time2379_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

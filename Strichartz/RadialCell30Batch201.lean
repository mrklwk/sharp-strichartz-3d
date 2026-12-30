module

public import Strichartz.RadialCell30Sound
import all Strichartz.RadialCell30Sound
public import Strichartz.RadialEndpoint30NormBatch201
import all Strichartz.RadialEndpoint30NormBatch201
public import Strichartz.RadialAssembly30TimeBatch201
import all Strichartz.RadialAssembly30TimeBatch201

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

def cell2010 : CellCertificate := {
  arc := arc015
  norm := norm2010
  time := time2010
  geometry := ⟨(23/50),(65743/100000),(482769/500000),(881273/1000000)⟩
  tangent := ⟨146591,38692,98251⟩
}
theorem cell2010_valid : cell2010.Valid where
  arc := arc015_valid
  norm := norm2010_valid
  time := time2010_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2011 : CellCertificate := {
  arc := arc017
  norm := norm2011
  time := time2011
  geometry := ⟨(93/200),(719707/1000000),(48341/50000),(87143/100000)⟩
  tangent := ⟨147757,39299,97733⟩
}
theorem cell2011_valid : cell2011.Valid where
  arc := arc017_valid
  norm := norm2011_valid
  time := time2011_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2012 : CellCertificate := {
  arc := arc018
  norm := norm2012
  time := time2012
  geometry := ⟨(47/100),(719707/1000000),(48341/50000),(87143/100000)⟩
  tangent := ⟨147757,39299,97733⟩
}
theorem cell2012_valid : cell2012.Valid where
  arc := arc018_valid
  norm := norm2012_valid
  time := time2012_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2013 : CellCertificate := {
  arc := arc019
  norm := norm2013
  time := time2013
  geometry := ⟨(19/40),(719707/1000000),(48341/50000),(87143/100000)⟩
  tangent := ⟨147757,39299,97733⟩
}
theorem cell2013_valid : cell2013.Valid where
  arc := arc019_valid
  norm := norm2013_valid
  time := time2013_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2014 : CellCertificate := {
  arc := arc020
  norm := norm2014
  time := time2014
  geometry := ⟨(12/25),(719707/1000000),(48341/50000),(87143/100000)⟩
  tangent := ⟨147757,39299,97733⟩
}
theorem cell2014_valid : cell2014.Valid where
  arc := arc020_valid
  norm := norm2014_valid
  time := time2014_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2015 : CellCertificate := {
  arc := arc021
  norm := norm2015
  time := time2015
  geometry := ⟨(97/200),(719707/1000000),(48341/50000),(87143/100000)⟩
  tangent := ⟨147757,39299,97733⟩
}
theorem cell2015_valid : cell2015.Valid where
  arc := arc021_valid
  norm := norm2015_valid
  time := time2015_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2016 : CellCertificate := {
  arc := arc022
  norm := norm2016
  time := time2016
  geometry := ⟨(49/100),(719707/1000000),(48341/50000),(87143/100000)⟩
  tangent := ⟨147757,39299,97733⟩
}
theorem cell2016_valid : cell2016.Valid where
  arc := arc022_valid
  norm := norm2016_valid
  time := time2016_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2017 : CellCertificate := {
  arc := arc023
  norm := norm2017
  time := time2017
  geometry := ⟨(99/200),(719707/1000000),(48341/50000),(87143/100000)⟩
  tangent := ⟨147757,39299,97733⟩
}
theorem cell2017_valid : cell2017.Valid where
  arc := arc023_valid
  norm := norm2017_valid
  time := time2017_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2018 : CellCertificate := {
  arc := arc025
  norm := norm2018
  time := time2018
  geometry := ⟨(199/400),(719707/1000000),(48341/50000),(87143/100000)⟩
  tangent := ⟨147757,39299,97733⟩
}
theorem cell2018_valid : cell2018.Valid where
  arc := arc025_valid
  norm := norm2018_valid
  time := time2018_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

def cell2019 : CellCertificate := {
  arc := arc026
  norm := norm2019
  time := time2019
  geometry := ⟨(1/2),(719707/1000000),(48341/50000),(87143/100000)⟩
  tangent := ⟨147757,39299,97733⟩
}
theorem cell2019_valid : cell2019.Valid where
  arc := arc026_valid
  norm := norm2019_valid
  time := time2019_valid
  range := by decide +kernel
  weights := by decide +kernel
  tangent := by decide +kernel
  tangent_a := by decide +kernel
  tangent_β := by decide +kernel

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30

module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch200
import all Strichartz.RadialCell30Batch200
public import Strichartz.RadialCell30Batch201
import all Strichartz.RadialCell30Batch201
public import Strichartz.RadialCell30Batch202
import all Strichartz.RadialCell30Batch202
public import Strichartz.RadialCell30Batch203
import all Strichartz.RadialCell30Batch203
public import Strichartz.RadialCell30Batch204
import all Strichartz.RadialCell30Batch204

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band073 : CellBand := ⟨(127/250),(64/125),[
⟨(0/1),(41/200),cell2001⟩,
⟨(41/200),(123/400),cell2002⟩,
⟨(123/400),(287/800),cell2003⟩,
⟨(287/800),(41/100),cell2004⟩,
⟨(41/100),(169/400),cell2005⟩,
⟨(169/400),(87/200),cell2006⟩,
⟨(87/200),(353/800),cell2007⟩,
⟨(353/800),(179/400),cell2008⟩,
⟨(179/400),(363/800),cell2009⟩,
⟨(363/800),(23/50),cell2010⟩,
⟨(23/50),(93/200),cell2011⟩,
⟨(93/200),(47/100),cell2012⟩,
⟨(47/100),(19/40),cell2013⟩,
⟨(19/40),(12/25),cell2014⟩,
⟨(12/25),(97/200),cell2015⟩,
⟨(97/200),(49/100),cell2016⟩,
⟨(49/100),(99/200),cell2017⟩,
⟨(99/200),(199/400),cell2018⟩,
⟨(199/400),(1/2),cell2019⟩,
⟨(1/2),(6289/12500),cell2020⟩,
⟨(6289/12500),(81/160),cell2021⟩,
⟨(81/160),(50937/100000),cell2022⟩,
⟨(50937/100000),(41/80),cell2023⟩,
⟨(41/80),(25781/50000),cell2024⟩,
⟨(25781/50000),(83/160),cell2025⟩,
⟨(83/160),(21/40),cell2026⟩,
⟨(21/40),(17/32),cell2027⟩,
⟨(17/32),(43/80),cell2028⟩,
⟨(43/80),(27031/50000),cell2029⟩,
⟨(27031/50000),(87/160),cell2030⟩,
⟨(87/160),(54687/100000),cell2031⟩,
⟨(54687/100000),(11/20),cell2032⟩,
⟨(11/20),(89/160),cell2033⟩,
⟨(89/160),(9/16),cell2034⟩,
⟨(9/16),(23/40),cell2035⟩,
⟨(23/40),(47/80),cell2036⟩,
⟨(47/80),(3/5),cell2037⟩,
⟨(3/5),(31/50),cell2038⟩,
⟨(31/50),(16/25),cell2039⟩,
⟨(16/25),(17/25),cell2040⟩,
⟨(17/25),(4/5),cell2041⟩,
⟨(4/5),(1/1),cell2042⟩]⟩
theorem band073_valid : ∀c∈band073.value,c.value.Valid := by
  simp only [band073, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell2001_valid,cell2002_valid,cell2003_valid,cell2004_valid,cell2005_valid,cell2006_valid,cell2007_valid,cell2008_valid,cell2009_valid,cell2010_valid,cell2011_valid,cell2012_valid,cell2013_valid,cell2014_valid,cell2015_valid,cell2016_valid,cell2017_valid,cell2018_valid,cell2019_valid,cell2020_valid,cell2021_valid,cell2022_valid,cell2023_valid,cell2024_valid,cell2025_valid,cell2026_valid,cell2027_valid,cell2028_valid,cell2029_valid,cell2030_valid,cell2031_valid,cell2032_valid,cell2033_valid,cell2034_valid,cell2035_valid,cell2036_valid,cell2037_valid,cell2038_valid,cell2039_valid,cell2040_valid,cell2041_valid,cell2042_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

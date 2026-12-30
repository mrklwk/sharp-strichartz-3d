module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch196
import all Strichartz.RadialCell30Batch196
public import Strichartz.RadialCell30Batch197
import all Strichartz.RadialCell30Batch197
public import Strichartz.RadialCell30Batch198
import all Strichartz.RadialCell30Batch198
public import Strichartz.RadialCell30Batch199
import all Strichartz.RadialCell30Batch199
public import Strichartz.RadialCell30Batch200
import all Strichartz.RadialCell30Batch200

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band072 : CellBand := ⟨(63/125),(127/250),[
⟨(0/1),(41/200),cell1960⟩,
⟨(41/200),(123/400),cell1961⟩,
⟨(123/400),(287/800),cell1962⟩,
⟨(287/800),(41/100),cell1963⟩,
⟨(41/100),(169/400),cell1964⟩,
⟨(169/400),(87/200),cell1965⟩,
⟨(87/200),(179/400),cell1966⟩,
⟨(179/400),(363/800),cell1967⟩,
⟨(363/800),(23/50),cell1968⟩,
⟨(23/50),(93/200),cell1969⟩,
⟨(93/200),(47/100),cell1970⟩,
⟨(47/100),(19/40),cell1971⟩,
⟨(19/40),(12/25),cell1972⟩,
⟨(12/25),(97/200),cell1973⟩,
⟨(97/200),(49/100),cell1974⟩,
⟨(49/100),(99/200),cell1975⟩,
⟨(99/200),(199/400),cell1976⟩,
⟨(199/400),(1/2),cell1977⟩,
⟨(1/2),(6289/12500),cell1978⟩,
⟨(6289/12500),(81/160),cell1979⟩,
⟨(81/160),(50937/100000),cell1980⟩,
⟨(50937/100000),(41/80),cell1981⟩,
⟨(41/80),(25781/50000),cell1982⟩,
⟨(25781/50000),(83/160),cell1983⟩,
⟨(83/160),(21/40),cell1984⟩,
⟨(21/40),(17/32),cell1985⟩,
⟨(17/32),(43/80),cell1986⟩,
⟨(43/80),(27031/50000),cell1987⟩,
⟨(27031/50000),(87/160),cell1988⟩,
⟨(87/160),(54687/100000),cell1989⟩,
⟨(54687/100000),(11/20),cell1990⟩,
⟨(11/20),(89/160),cell1991⟩,
⟨(89/160),(9/16),cell1992⟩,
⟨(9/16),(23/40),cell1993⟩,
⟨(23/40),(47/80),cell1994⟩,
⟨(47/80),(3/5),cell1995⟩,
⟨(3/5),(31/50),cell1996⟩,
⟨(31/50),(16/25),cell1997⟩,
⟨(16/25),(17/25),cell1998⟩,
⟨(17/25),(4/5),cell1999⟩,
⟨(4/5),(1/1),cell2000⟩]⟩
theorem band072_valid : ∀c∈band072.value,c.value.Valid := by
  simp only [band072, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1960_valid,cell1961_valid,cell1962_valid,cell1963_valid,cell1964_valid,cell1965_valid,cell1966_valid,cell1967_valid,cell1968_valid,cell1969_valid,cell1970_valid,cell1971_valid,cell1972_valid,cell1973_valid,cell1974_valid,cell1975_valid,cell1976_valid,cell1977_valid,cell1978_valid,cell1979_valid,cell1980_valid,cell1981_valid,cell1982_valid,cell1983_valid,cell1984_valid,cell1985_valid,cell1986_valid,cell1987_valid,cell1988_valid,cell1989_valid,cell1990_valid,cell1991_valid,cell1992_valid,cell1993_valid,cell1994_valid,cell1995_valid,cell1996_valid,cell1997_valid,cell1998_valid,cell1999_valid,cell2000_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

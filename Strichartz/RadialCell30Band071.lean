module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch191
import all Strichartz.RadialCell30Batch191
public import Strichartz.RadialCell30Batch192
import all Strichartz.RadialCell30Batch192
public import Strichartz.RadialCell30Batch193
import all Strichartz.RadialCell30Batch193
public import Strichartz.RadialCell30Batch194
import all Strichartz.RadialCell30Batch194
public import Strichartz.RadialCell30Batch195
import all Strichartz.RadialCell30Batch195

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band071 : CellBand := ⟨(1/2),(63/125),[
⟨(0/1),(41/200),cell1919⟩,
⟨(41/200),(123/400),cell1920⟩,
⟨(123/400),(287/800),cell1921⟩,
⟨(287/800),(41/100),cell1922⟩,
⟨(41/100),(169/400),cell1923⟩,
⟨(169/400),(87/200),cell1924⟩,
⟨(87/200),(179/400),cell1925⟩,
⟨(179/400),(363/800),cell1926⟩,
⟨(363/800),(23/50),cell1927⟩,
⟨(23/50),(93/200),cell1928⟩,
⟨(93/200),(47/100),cell1929⟩,
⟨(47/100),(19/40),cell1930⟩,
⟨(19/40),(12/25),cell1931⟩,
⟨(12/25),(97/200),cell1932⟩,
⟨(97/200),(49/100),cell1933⟩,
⟨(49/100),(99/200),cell1934⟩,
⟨(99/200),(199/400),cell1935⟩,
⟨(199/400),(1/2),cell1936⟩,
⟨(1/2),(6289/12500),cell1937⟩,
⟨(6289/12500),(81/160),cell1938⟩,
⟨(81/160),(50937/100000),cell1939⟩,
⟨(50937/100000),(41/80),cell1940⟩,
⟨(41/80),(83/160),cell1941⟩,
⟨(83/160),(21/40),cell1942⟩,
⟨(21/40),(17/32),cell1943⟩,
⟨(17/32),(43/80),cell1944⟩,
⟨(43/80),(27031/50000),cell1945⟩,
⟨(27031/50000),(87/160),cell1946⟩,
⟨(87/160),(54687/100000),cell1947⟩,
⟨(54687/100000),(11/20),cell1948⟩,
⟨(11/20),(89/160),cell1949⟩,
⟨(89/160),(9/16),cell1950⟩,
⟨(9/16),(91/160),cell1951⟩,
⟨(91/160),(23/40),cell1952⟩,
⟨(23/40),(47/80),cell1953⟩,
⟨(47/80),(3/5),cell1954⟩,
⟨(3/5),(31/50),cell1955⟩,
⟨(31/50),(16/25),cell1956⟩,
⟨(16/25),(17/25),cell1957⟩,
⟨(17/25),(4/5),cell1958⟩,
⟨(4/5),(1/1),cell1959⟩]⟩
theorem band071_valid : ∀c∈band071.value,c.value.Valid := by
  simp only [band071, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell1919_valid,cell1920_valid,cell1921_valid,cell1922_valid,cell1923_valid,cell1924_valid,cell1925_valid,cell1926_valid,cell1927_valid,cell1928_valid,cell1929_valid,cell1930_valid,cell1931_valid,cell1932_valid,cell1933_valid,cell1934_valid,cell1935_valid,cell1936_valid,cell1937_valid,cell1938_valid,cell1939_valid,cell1940_valid,cell1941_valid,cell1942_valid,cell1943_valid,cell1944_valid,cell1945_valid,cell1946_valid,cell1947_valid,cell1948_valid,cell1949_valid,cell1950_valid,cell1951_valid,cell1952_valid,cell1953_valid,cell1954_valid,cell1955_valid,cell1956_valid,cell1957_valid,cell1958_valid,cell1959_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

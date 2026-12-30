module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch213
import all Strichartz.RadialCell30Batch213
public import Strichartz.RadialCell30Batch214
import all Strichartz.RadialCell30Batch214
public import Strichartz.RadialCell30Batch215
import all Strichartz.RadialCell30Batch215
public import Strichartz.RadialCell30Batch216
import all Strichartz.RadialCell30Batch216
public import Strichartz.RadialCell30Batch217
import all Strichartz.RadialCell30Batch217

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band076 : CellBand := ⟨(13/25),(131/250),[
⟨(0/1),(41/200),cell2132⟩,
⟨(41/200),(123/400),cell2133⟩,
⟨(123/400),(287/800),cell2134⟩,
⟨(287/800),(38437/100000),cell2135⟩,
⟨(38437/100000),(41/100),cell2136⟩,
⟨(41/100),(169/400),cell2137⟩,
⟨(169/400),(87/200),cell2138⟩,
⟨(87/200),(353/800),cell2139⟩,
⟨(353/800),(179/400),cell2140⟩,
⟨(179/400),(363/800),cell2141⟩,
⟨(363/800),(45687/100000),cell2142⟩,
⟨(45687/100000),(23/50),cell2143⟩,
⟨(23/50),(93/200),cell2144⟩,
⟨(93/200),(47/100),cell2145⟩,
⟨(47/100),(19/40),cell2146⟩,
⟨(19/40),(12/25),cell2147⟩,
⟨(12/25),(97/200),cell2148⟩,
⟨(97/200),(49/100),cell2149⟩,
⟨(49/100),(197/400),cell2150⟩,
⟨(197/400),(99/200),cell2151⟩,
⟨(99/200),(199/400),cell2152⟩,
⟨(199/400),(1/2),cell2153⟩,
⟨(1/2),(6289/12500),cell2154⟩,
⟨(6289/12500),(81/160),cell2155⟩,
⟨(81/160),(50937/100000),cell2156⟩,
⟨(50937/100000),(41/80),cell2157⟩,
⟨(41/80),(83/160),cell2158⟩,
⟨(83/160),(21/40),cell2159⟩,
⟨(21/40),(17/32),cell2160⟩,
⟨(17/32),(43/80),cell2161⟩,
⟨(43/80),(87/160),cell2162⟩,
⟨(87/160),(11/20),cell2163⟩,
⟨(11/20),(89/160),cell2164⟩,
⟨(89/160),(9/16),cell2165⟩,
⟨(9/16),(23/40),cell2166⟩,
⟨(23/40),(47/80),cell2167⟩,
⟨(47/80),(3/5),cell2168⟩,
⟨(3/5),(31/50),cell2169⟩,
⟨(31/50),(16/25),cell2170⟩,
⟨(16/25),(17/25),cell2171⟩,
⟨(17/25),(4/5),cell2172⟩,
⟨(4/5),(1/1),cell2173⟩]⟩
theorem band076_valid : ∀c∈band076.value,c.value.Valid := by
  simp only [band076, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell2132_valid,cell2133_valid,cell2134_valid,cell2135_valid,cell2136_valid,cell2137_valid,cell2138_valid,cell2139_valid,cell2140_valid,cell2141_valid,cell2142_valid,cell2143_valid,cell2144_valid,cell2145_valid,cell2146_valid,cell2147_valid,cell2148_valid,cell2149_valid,cell2150_valid,cell2151_valid,cell2152_valid,cell2153_valid,cell2154_valid,cell2155_valid,cell2156_valid,cell2157_valid,cell2158_valid,cell2159_valid,cell2160_valid,cell2161_valid,cell2162_valid,cell2163_valid,cell2164_valid,cell2165_valid,cell2166_valid,cell2167_valid,cell2168_valid,cell2169_valid,cell2170_valid,cell2171_valid,cell2172_valid,cell2173_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

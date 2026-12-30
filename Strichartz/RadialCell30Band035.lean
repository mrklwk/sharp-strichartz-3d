module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch029
import all Strichartz.RadialCell30Batch029
public import Strichartz.RadialCell30Batch030
import all Strichartz.RadialCell30Batch030
public import Strichartz.RadialCell30Batch031
import all Strichartz.RadialCell30Batch031
public import Strichartz.RadialCell30Batch032
import all Strichartz.RadialCell30Batch032

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band035 : CellBand := ⟨(89/250),(9/25),[
⟨(0/1),(41/100),cell0296⟩,
⟨(41/100),(87/200),cell0297⟩,
⟨(87/200),(23/50),cell0298⟩,
⟨(23/50),(47/100),cell0299⟩,
⟨(47/100),(12/25),cell0300⟩,
⟨(12/25),(49/100),cell0301⟩,
⟨(49/100),(99/200),cell0302⟩,
⟨(99/200),(1/2),cell0303⟩,
⟨(1/2),(81/160),cell0304⟩,
⟨(81/160),(41/80),cell0305⟩,
⟨(41/80),(83/160),cell0306⟩,
⟨(83/160),(21/40),cell0307⟩,
⟨(21/40),(17/32),cell0308⟩,
⟨(17/32),(43/80),cell0309⟩,
⟨(43/80),(27031/50000),cell0310⟩,
⟨(27031/50000),(87/160),cell0311⟩,
⟨(87/160),(54687/100000),cell0312⟩,
⟨(54687/100000),(11/20),cell0313⟩,
⟨(11/20),(89/160),cell0314⟩,
⟨(89/160),(9/16),cell0315⟩,
⟨(9/16),(91/160),cell0316⟩,
⟨(91/160),(23/40),cell0317⟩,
⟨(23/40),(93/160),cell0318⟩,
⟨(93/160),(47/80),cell0319⟩,
⟨(47/80),(19/32),cell0320⟩,
⟨(19/32),(3/5),cell0321⟩,
⟨(3/5),(61/100),cell0322⟩,
⟨(61/100),(31/50),cell0323⟩,
⟨(31/50),(16/25),cell0324⟩,
⟨(16/25),(33/50),cell0325⟩,
⟨(33/50),(17/25),cell0326⟩,
⟨(17/25),(37/50),cell0327⟩,
⟨(37/50),(4/5),cell0328⟩,
⟨(4/5),(1/1),cell0329⟩]⟩
theorem band035_valid : ∀c∈band035.value,c.value.Valid := by
  simp only [band035, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0296_valid,cell0297_valid,cell0298_valid,cell0299_valid,cell0300_valid,cell0301_valid,cell0302_valid,cell0303_valid,cell0304_valid,cell0305_valid,cell0306_valid,cell0307_valid,cell0308_valid,cell0309_valid,cell0310_valid,cell0311_valid,cell0312_valid,cell0313_valid,cell0314_valid,cell0315_valid,cell0316_valid,cell0317_valid,cell0318_valid,cell0319_valid,cell0320_valid,cell0321_valid,cell0322_valid,cell0323_valid,cell0324_valid,cell0325_valid,cell0326_valid,cell0327_valid,cell0328_valid,cell0329_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

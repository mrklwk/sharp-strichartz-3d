module

public import Strichartz.RadialCell30Cover
import all Strichartz.RadialCell30Cover
public import Strichartz.RadialCell30Batch027
import all Strichartz.RadialCell30Batch027
public import Strichartz.RadialCell30Batch028
import all Strichartz.RadialCell30Batch028
public import Strichartz.RadialCell30Batch029
import all Strichartz.RadialCell30Batch029

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
def band034 : CellBand := ⟨(44/125),(89/250),[
⟨(0/1),(41/100),cell0279⟩,
⟨(41/100),(23/50),cell0280⟩,
⟨(23/50),(12/25),cell0281⟩,
⟨(12/25),(1/2),cell0282⟩,
⟨(1/2),(41/80),cell0283⟩,
⟨(41/80),(21/40),cell0284⟩,
⟨(21/40),(43/80),cell0285⟩,
⟨(43/80),(11/20),cell0286⟩,
⟨(11/20),(9/16),cell0287⟩,
⟨(9/16),(23/40),cell0288⟩,
⟨(23/40),(47/80),cell0289⟩,
⟨(47/80),(3/5),cell0290⟩,
⟨(3/5),(31/50),cell0291⟩,
⟨(31/50),(16/25),cell0292⟩,
⟨(16/25),(17/25),cell0293⟩,
⟨(17/25),(4/5),cell0294⟩,
⟨(4/5),(1/1),cell0295⟩]⟩
theorem band034_valid : ∀c∈band034.value,c.value.Valid := by
  simp only [band034, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨cell0279_valid,cell0280_valid,cell0281_valid,cell0282_valid,cell0283_valid,cell0284_valid,cell0285_valid,cell0286_valid,cell0287_valid,cell0288_valid,cell0289_valid,cell0290_valid,cell0291_valid,cell0292_valid,cell0293_valid,cell0294_valid,cell0295_valid⟩
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.CompleteCells

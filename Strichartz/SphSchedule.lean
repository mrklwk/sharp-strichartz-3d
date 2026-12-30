module

public import Strichartz.SphScheduleBoxes
import all Strichartz.SphScheduleBoxes

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Matching the certificate records to the ordered list of mode triples.
Each stable split preserves the multiset. Only the final equality of
lists is decided by the kernel, with all three bands compared in full. -/
namespace Strichartz.Free.Gauss.Zonal
open Cost

private def stamp (p : Triple) : ℕ :=
  let a := p.1.headD (0,0)
  let b := p.2.1.headD (0,0)
  let c := p.2.2.headD (0,0)
  let d := 2*c.1+c.2
  let i := 2*a.1+a.2
  (((d*32+i)*8+a.2/2)*8+b.2/2)*8+c.2/2

private def radix : ℕ → List Triple → List Triple
  | 0,s => s
  | n+1,s =>
    let t := radix n s
    let f := fun p => decide (stamp p / 2^n % 2 = 0)
    t.filter f ++ t.filter (fun p => !(f p))

private theorem radix_perm (n : ℕ) (s : List Triple) : (radix n s).Perm s := by
  induction n with
  | zero => exact List.Perm.refl s
  | succ n ih =>
    exact (List.filter_append_perm (fun p => decide (stamp p / 2^n % 2 = 0)) (radix n s)).trans ih

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
private theorem same_sort :
    (List.range 28).flatMap ordered = radix 19 (Cost.Data.bids.flatMap copies) := by
  decide +kernel

theorem schedule_perm : ((List.range 28).flatMap ordered).Perm (Cost.Data.bids.flatMap copies) := by
  rw [same_sort]
  exact radix_perm _ _

end Strichartz.Free.Gauss.Zonal

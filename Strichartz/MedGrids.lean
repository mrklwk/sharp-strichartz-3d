module

public import Strichartz.MedSweepGram
import all Strichartz.MedSweepGram
public import Strichartz.MedApprox
import all Strichartz.MedApprox

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The signed product, integer elimination, scaling and perturbation
bound give the required dual inequality on every real column vector. -/
namespace Strichartz.Med
open Finset Free.Stability.Hermite

variable (N a b : ℕ) (w : Mat)

theorem grids_sound (X : ℕ → Grid a b)
    (h : checkGrids a b (coeffC (bin N) a b w) (coeffD (bin N) a b)
      (coeffK (bin N) a b) X = true) :
    Medium.Contra a b mass (fun i => delta (w i.1 i.2)) := by
  let e := root ((a+1)*(b+1)*(min a b+1))+1
  simp only [checkGrids,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  obtain ⟨⟨⟨he,he'⟩,hrows⟩,hs⟩ := h
  have hn : ∀ r ∈ cols a b, norm2 a b (X r) ≤ 2^62 := fun r hr =>
    (hrows r (mem_range.mp hr)).1
  refine perturbed a b w (fun i r => (gridAt a b (X r) i.1 i.2).toInt)
    (by unfold e; omega : 0 < e) he he' (gram_bound a b e X hn hs) ?_
  intro i hi r hr
  have hg := (hrows r (mem_range.mp hr)).2
  simp only [gridOK,List.all_eq_true,List.mem_range] at hg
  simp only [box,mem_product,mem_range] at hi
  exact A_near N a b w i r hr _ (hg i.1 hi.1 i.2 hi.2)

theorem matrix_sound (h : matrix (bin N) a b w = true) :
    Medium.Contra a b mass (fun i => delta (w i.1 i.2)) := by
  simp only [matrix,cache_eq] at h
  exact grids_sound N a b w _ h

end Strichartz.Med

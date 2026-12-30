module

public import Strichartz.CostAngular
import all Strichartz.CostAngular

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact grouping of every allowed radial and angular index into
one of the 100 columns. -/
namespace Strichartz.Cost
open Free.Gauss.Spectrum Finset
abbrev Index := ℕ × ℕ
def Mode.key (m : Mode) : Index := (m.n,m.l)
def group (s : Index) : Index :=
  let d := 2*s.1+s.2
  if d < 16 then s else if 46 ≤ d then (23,0) else (d/2,d%2)

noncomputable def factor (j : Index) := coeff j.1 j.2
theorem group_le (j : Index) : factor j ≤ factor (group j) := by
  unfold group factor
  dsimp only
  split
  · exact le_rfl
  · split
    · next h => exact last_group h
    · exact grouped _ _

namespace Data
def keys := modes.map Mode.key
def atKey (i : ℕ) : Index := keys[i]?.getD (0,0)
theorem unique : keys.Nodup := by decide +kernel
theorem labels : modes.map Mode.i = List.range 100 := by decide +kernel
theorem indexed : ∀ m ∈ modes, atKey m.i = m.key := by decide +kernel

set_option maxHeartbeats 0 in
theorem represented (s : Index) (h : Allowed s.1 s.2) : group s ∈ keys := by
  have h₁ : ∀ a : Fin 8, ∀ b : Fin 16, 2*a.val+b.val < 16 →
      2 ≤ 2*a.val+b.val → (a.val,b.val) ≠ (1,0) → (a.val,b.val) ∈ keys := by decide +kernel
  have h₂ : ∀ d : Fin 46, 16 ≤ d.val → (d.val/2,d.val%2) ∈ keys := by decide +kernel
  obtain ⟨n,l⟩ := s
  unfold Allowed at h
  dsimp only at h
  unfold group
  dsimp only
  split
  · apply h₁ ⟨n,by omega⟩ ⟨l,by omega⟩ (by dsimp; omega) (by dsimp; omega)
    simp
    omega
  · split
    · exact (by decide +kernel : (23,0) ∈ keys)
    · exact h₂ ⟨2*n+l,by omega⟩ (by dsimp; omega)

noncomputable section
variable (S : Finset Index) (w : Index → ℝ)

def amount (k : Index) := ∑ j ∈ S with group j = k, w j
def vector (i : ℕ) := amount S w (atKey i)
def quad := ∑ j ∈ S, factor j * w j

theorem vector_nonneg (h : ∀ j ∈ S, 0 ≤ w j) (i : ℕ) : 0 ≤ vector S w i :=
  sum_nonneg fun j hj => h j (mem_filter.mp hj).1

theorem vector_unit (h : ∀ j ∈ S, Allowed j.1 j.2) (hu : ∑ j ∈ S, w j = 1) :
    val (vector S w) unit = 1 := by
  have h₀ := sum_fiberwise_of_maps_to (s := S) (t := keys.toFinset) (g := group)
    (fun i hi => List.mem_toFinset.mpr (represented i (h i hi))) w
  rw [List.sum_toFinset _ unique,hu] at h₀
  change (keys.map (amount S w)).sum = 1 at h₀
  simp only [val,unit,ids,read,← labels,keys,List.map_map,Function.comp_def,Nat.cast_one,one_mul] at h₀ ⊢
  exact h₀

theorem vector_quad (h : ∀ j ∈ S, Allowed j.1 j.2) (hw : ∀ j ∈ S, 0 ≤ w j) :
    quad S w ≤ (modes.map (Mode.term (vector S w))).sum := by
  have h₀ := sum_fiberwise_of_maps_to (s := S) (t := keys.toFinset) (g := group)
    (fun i hi => List.mem_toFinset.mpr (represented i (h i hi))) (fun j => factor j * w j)
  unfold quad
  rw [← h₀]
  refine le_trans (b := ∑ k ∈ keys.toFinset, factor k * amount S w k) ?_ ?_
  · apply sum_le_sum
    intro k hk
    rw [amount,mul_sum]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨ha,hb⟩ := mem_filter.mp hj
    exact mul_le_mul_of_nonneg_right ((group_le _).trans_eq (congrArg factor hb)) (hw j ha)
  · apply le_of_eq
    rw [List.sum_toFinset _ unique,keys,List.map_map]
    apply congrArg List.sum
    refine List.map_congr_left fun m hm => ?_
    simp only [Function.comp_def,Mode.term,vector,indexed _ hm]
    rfl

theorem linear_bound (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) :
    9/8*(modes.map (Mode.term p)).sum ≤ second p := by
  have h := mode_list p modes modes_pass hp
  rw [mode_cost,mode_extra] at h
  have he : val p [(1,857372769),(3,1714745538)] = 857372769*p 1+1714745538*p 3 := by
    norm_num [val,read]
  rw [he] at h
  unfold second
  norm_num [Q] at h ⊢
  linarith only [h]

theorem exact_quad (h : ∀ j ∈ S, Allowed j.1 j.2) (hw : ∀ j ∈ S, 0 ≤ w j) :
    9/8*quad S w ≤ second (vector S w) :=
  (mul_le_mul_of_nonneg_left (vector_quad S w h hw) (by norm_num : (0:ℝ) ≤ 9/8)).trans
    (linear_bound _ (vector_nonneg S w hw))

theorem radial_integral : quad S w =
    ∑ j ∈ S, (∫ x, radialMode j.1 j.2 (3/5*x)^2 ∂gammaLaw)*w j := by
  simp only [scaled_integral,quad,factor]

end
end Data
end Strichartz.Cost

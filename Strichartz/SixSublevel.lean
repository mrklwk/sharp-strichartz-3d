module

public import Strichartz.SixSlotMap
import all Strichartz.SixSlotMap

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Bounds for the slot moment on finite-energy sets. The center lies
in a closed ball and the relative energy lies in a closed interval. -/
noncomputable section
open MeasureTheory Real Metric Set
open scoped ComplexConjugate
namespace Strichartz.Free.Stability.Six

private theorem coord_energy (k : ℝ) (M : Phase) :
    energy M = ‖(coord k M).1‖^2 + 2*(coord k M).2 := by
  unfold coord
  dsimp only
  ring

theorem relative_nonneg (n : ℕ) (y : (stack n).α) :
    0 ≤ (coord ((n:ℝ)+1) ((stack n).moment y)).2 := by
  induction n with
  | zero =>
    change 0 ≤ (coord (↑(0:ℕ)+1) (momentum y)).2
    simp only [Nat.cast_zero,zero_add,coord_one,le_refl]
  | succ n ih =>
    rw [Nat.cast_succ,show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
    change 0 ≤ (coord ((n:ℝ)+2) ((stack n).more.moment y)).2
    rw [split_coord]
    exact add_nonneg (by positivity) (ih y.2)

theorem energy_nonneg (n : ℕ) (y : (stack n).α) :
    0 ≤ energy ((stack n).moment y) := by
  rw [coord_energy ((n:ℝ)+1)]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (relative_nonneg n y))

private theorem split_energy (n : ℕ) (y : (stack n).more.α) :
    energy ((stack n).more.moment y) =
      ‖(splitSlot n y).1‖^2 + 2*(‖(splitSlot n y).2.1‖^2/2+(splitSlot n y).2.2) := by
  rw [coord_energy ((n:ℝ)+2),split_coord]

theorem split_bounded (n : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : (stack n).more.α,
      energy ((stack n).more.moment y) ≤ R → ‖(splitSlot n y).2.1‖ ≤ C := by
  refine ⟨√R,sqrt_nonneg _,?_⟩
  intro y hy
  have h : 0 ≤ (splitSlot n y).2.2 := relative_nonneg n y.2
  rw [split_energy] at hy
  apply le_sqrt_of_sq_le
  linarith only [h,hy,sq_nonneg ‖(splitSlot n y).1‖]

private theorem poly_cont {α : Type} [TopologicalSpace α] {u : α → ℂ} {s : α → ℝ}
    (k a b : ℕ) (hu : Continuous u) (hs : Continuous s) :
    Continuous (fun x => momentPoly k a b (u x) (s x)) := by
  unfold momentPoly
  apply continuous_finsetSum
  intro j _
  simp only [div_eq_mul_inv]
  fun_prop

theorem slot_continuous (k a b : ℕ) : Continuous (slotPoly k a b) := by
  unfold slotPoly
  apply poly_cont
  · exact (zeta_continuous.comp (show Continuous (fun M : Phase => M.ofLp.1) by fun_prop)).div_const _
  · exact (coord_cont _).snd

theorem slot_measurable (k a b : ℕ) : Measurable (slotPoly k a b) :=
  (slot_continuous k a b).measurable

theorem slot_bounded (n a b : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : (stack n).more.α,
      energy ((stack n).more.moment y) ≤ R →
      ‖slotPoly (n+2) a b ((stack n).more.moment y)‖ ≤ C := by
  let F := fun z : Plane₂ × ℝ => momentPoly (n+2) a b
    (zeta z.1 / (↑√((n:ℝ)+2):ℂ)) z.2
  have hc : Continuous F := poly_cont _ _ _
    ((zeta_continuous.comp continuous_fst).div_const _) continuous_snd
  have hk := (isCompact_closedBall (0:Plane₂) √R).prod (isCompact_Icc (a := 0) (b := R/2))
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro y hy
  rw [split_poly]
  rw [split_energy] at hy
  have h : 0 ≤ (splitSlot n y).2.2 := relative_nonneg n y.2
  have hs : 0 ≤ ‖(splitSlot n y).2.1‖^2/2+(splitSlot n y).2.2 := by positivity
  refine le_trans (hC ((splitSlot n y).1,‖(splitSlot n y).2.1‖^2/2+(splitSlot n y).2.2)
    ⟨?_,hs,?_⟩) (le_max_left _ _)
  · rw [mem_closedBall,dist_zero_right]
    apply le_sqrt_of_sq_le
    dsimp only
    linarith only [hy,hs]
  · dsimp only
    linarith only [hy,sq_nonneg ‖(splitSlot n y).1‖]

end Strichartz.Free.Stability.Six

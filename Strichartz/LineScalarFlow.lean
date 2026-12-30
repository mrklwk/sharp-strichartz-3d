module

public import Strichartz.LineScalarSquare
import all Strichartz.LineScalarSquare
public import Strichartz.LineScalarBarrier
import all Strichartz.LineScalarBarrier

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Propagation of the endpoint estimate down the variation. -/
noncomputable section
namespace Strichartz.Free.LineScalar

private theorem dbarrier (x : ℝ) :
    HasDerivAt barrier (-(g x+x*dg x)) x := by
  let h := hasDerivAt_id' x
  have hg : HasDerivAt g (dg x) x := by
    convert ((((h.const_mul (16/5:ℝ)).const_sub (47/100:ℝ)).add
      ((h.pow 2).const_mul (113/10:ℝ))).sub ((h.pow 3).const_mul 13)) using 1
    · funext y
      rfl
    · unfold dg
      ring
  unfold barrier
  simpa only [one_mul,Pi.mul_def,g] using (h.mul hg).const_sub (1:ℝ)

theorem propagate (L : ℝ → ℝ)
    (he : L (1/4) ≤ barrier (1/4))
    (hl : ∀ x : ℝ, 0 < x → x ≤ 1/4 → ∃ v, HasDerivAt L v x ∧
      5/3*(L x-(1-x)^(2/3:ℝ)*R (x/(1-x))) ≤ x*v)
    {z : ℝ} (hz : 0 < z) (hu : z ≤ 1/4) :
    L z ≤ barrier z := by
  let W := fun x => (L x-barrier x)*x^(-5/3:ℝ)
  have hw (x : ℝ) (hx : x ∈ Set.Icc z (1/4)) : ∃ v, HasDerivAt W v x ∧ 0 ≤ v := by
    have hp := hz.trans_le hx.1
    obtain ⟨v,hv,h⟩ := hl x hp hx.2
    have hd := (hv.sub (dbarrier x)).mul
      ((hasDerivAt_id' x).rpow_const (p:=(-5/3:ℝ)) (.inl hp.ne'))
    refine ⟨_,hd,?_⟩
    simp only [Pi.sub_apply,Real.rpow_sub_one hp.ne']
    have hj := differential hp.le hx.2
    have hh : 0 ≤ x*(v+(g x+x*dg x))-5/3*(L x-barrier x) := by
      rw [show barrier x = 1-x*g x by rfl]
      linarith only [h,hj]
    apply nonneg_of_mul_nonneg_right _ hp
    field_simp
    linarith only [hh,mul_nonneg hh (Real.rpow_pos_of_pos hp (-5/3:ℝ)).le]
  have hm : MonotoneOn W (Set.Icc z (1/4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx
      obtain ⟨v,hv,_⟩ := hw x hx
      exact hv.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨v,hv,_⟩ := hw x (interior_subset hx)
      exact hv.differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨v,hv,h⟩ := hw x (interior_subset hx)
    rw [hv.deriv]
    exact h
  have hs := hm (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
  have hb : W (1/4) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (by positivity)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (hs.trans hb)
    (Real.rpow_pos_of_pos hz (-5/3:ℝ)))

end Strichartz.Free.LineScalar

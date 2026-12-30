module

public import Strichartz.HermiteEndpoints
import all Strichartz.HermiteEndpoints
public import Strichartz.HermiteTable
import all Strichartz.HermiteTable

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The analytic input can use one coordinate system at every tilt.
The symmetric mixed tensor needs only its block Parseval identity. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Gauss

def change (f : Index → ℂ) (l : ℝ) (i : Index) :=
  if i=(0,0) then ((1+l/2:ℝ):ℂ) * f (0,0) else f i

theorem y_change (f : Index → ℂ) (l : ℝ) : y (change f l) = y f := by
  ext i
  by_cases h : i=(0,0) <;> simp [y,change,h]

def mixed (f : Index → ℂ) (t : Index) :=
  let v := ends t.1 t.2 (f (0,0) * f t)
  if t=(0,0) then 0 else (∑ i ∈ box t.1 t.2, ‖v i‖^2) - projected t.1 t.2 v

theorem mixed_eq (f : Index → ℂ) (t : Index) :
    mixed f t = 2*‖f (0,0)‖^2*(1-p (t.1+t.2) t.2)*y f t := by
  by_cases h : t=(0,0)
  · simp [mixed,y,h]
  simp only [mixed,y,if_neg h,comp_ends _ _ _ h,norm_mul]
  ring

structure Frame (g G : PlaneH) where
  f : Index → ℂ
  supp : supported f
  vacuum : ‖f (0,0)‖^2 = overlap g G
  mass : HasSum (y f) (1-overlap g G)
  mixed_sum : HasSum (mixed f) (‖mix g G‖^2)
  tensor_sum : ∀ l : ℝ, HasSum (comp (change f l)) (‖tilted g G l‖^2)

def Frames := ∀ (g G : PlaneH) (a : ℂ), ‖g‖ = 1 → Width a G →
  below g (overlap g G) → 489/2500 ≤ overlap g G → Nonempty (Frame g G)

theorem Frames.analysis (hf : Frames) : Analysis := by
  intro g G a hg hG hm h₀ l _
  obtain ⟨d⟩ := hf g G a hg hG hm h₀
  refine ⟨{
    f := change d.f l
    supp := fun i h hi => by simp [change,h,d.supp i h hi]
    vacuum := ?_
    mass := by rw [y_change]; exact d.mass
    mix_sum := ?_
    projection := d.tensor_sum l
  }⟩
  · rw [change,if_pos rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      sq_abs,d.vacuum]
    ring
  · rw [y_change]
    exact d.mixed_sum.congr_fun (fun i => by rw [mixed_eq,d.vacuum])

theorem table_of_frames (hf : Frames) (hb : FiniteBlocks) : Table :=
  table_of_finite hf.analysis hb

end Strichartz.Free.Stability.Hermite

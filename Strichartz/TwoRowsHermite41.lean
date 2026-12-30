module

public import Strichartz.HermiteFrame
import all Strichartz.HermiteFrame
public import Strichartz.TwoRows41
import all Strichartz.TwoRows41

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Apply a fixed planar row after an arbitrary real change of the ground
coefficient. The three sums W, Z, V use the original nonconstant coefficients.
No maximizing-Gaussian assertion is made for the changed vector. -/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Free.Stability
open Gauss

theorem tilted_norm_real41 (g G : PlaneH) (l : ℝ) :
    ‖tilted g G l‖^2 = D g + l*moment g G + (l/2)^2*‖mix g G‖^2 := by
  rw [tilted,norm_add_sq (𝕜 := ℂ),inner_smul_right,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs]
  change ‖Q (ProductL2.tensor g g)‖^2 +
    2*((↑(l/2:ℝ):ℂ)*⟪Q (ProductL2.tensor g g),mix g G⟫_ℂ).re +
    (l/2)^2*‖mix g G‖^2 = _
  rw [Complex.re_ofReal_mul,D,moment]
  ring

namespace Hermite

set_option maxHeartbeats 1000000 in
theorem Row.frame_blocks41 (r : Row) (hr : r.check = true)
    (hq : r.Quartic) (hm : r.Middle) {g G : PlaneH} (e : Frame g G) :
    ∃ h : BlockData g G r.l r.lo r.hi,
      (∀ i, h.x i = r.x i.val) ∧
      (∀ l : ℝ, 2*overlap g G*(1+l/2)^2*h.Z - h.V ≤ ‖tilted g G l‖^2) := by
  have hx := (r.xy hr e.f e.mass.summable).hasSum
  have hz := (r.zy hr e.f e.mass.summable).hasSum
  have hv := (r.xyxy hr e.f e.mass.summable).hasSum
  have hmat (l : ℝ) :
      2*overlap g G*(1+l/2)^2*(∑' i, r.z i*y e.f i) -
        (∑' ij, r.pair e.f ij) ≤ ‖tilted g G l‖^2 := by
    have hsupp : supported (change e.f l) :=
      fun i h hi => by simp [change,h,e.supp i h hi]
    have hmass : HasSum (y (change e.f l)) (1-overlap g G) := by
      rw [y_change]; exact e.mass
    have hz' : HasSum (fun i => r.z i*y (change e.f l) i)
        (∑' i, r.z i*y e.f i) := by
      simpa only [y_change] using hz
    have hp : r.pair (change e.f l) = r.pair e.f := by
      funext ij
      simp only [Row.pair,y_change]
    have hv' : HasSum (r.pair (change e.f l)) (∑' ij, r.pair e.f ij) := by
      rw [hp]; exact hv
    have hh := r.matrix hr hq hm (change e.f l) hsupp hmass hz' hv' (e.tensor_sum l)
    have hzero : ‖change e.f l (0,0)‖^2 = overlap g G*(1+l/2)^2 := by
      rw [change,if_pos rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
        sq_abs,e.vacuum]
      ring
    rwa [hzero,← mul_assoc] at hh
  have hl : 0 ≤ (r.l:ℝ) := by exact_mod_cast (r.ok hr).2.2.2.1
  have hend (i : Index) : (1+(r.l:ℝ)/2)^2*r.z i =
      r.x i + ((r.l:ℝ)/2)^2*(1-p (i.1+i.2) i.2) := by
    rw [Row.z,mul_div_cancel₀ _ (by positivity)]
  have he : HasSum (fun i => 2*overlap g G*(1-p (i.1+i.2) i.2)*y e.f i)
      (‖mix g G‖^2) :=
    e.mixed_sum.congr_fun (fun i => by rw [mixed_eq,e.vacuum])
  exact ⟨{
    y := fun i => y e.f i.val
    x := fun i => r.x i.val
    z := fun i => r.z i.val
    p := fun i => p (i.val.1+i.val.2) i.val.2
    W := _
    Z := _
    V := _
    pos := fun i => y_nn e.f i.val
    weights := fun i => r.x_pos i.val
    mass := restrict e.supp e.mass (fun _ h => h)
    weighted := restrict e.supp hx (fun _ h => by simp [h])
    endpoint_sum := restrict e.supp hz (fun _ h => by simp [h])
    endpoint := fun i => hend i.val
    endpoint_geom := restrict e.supp he (fun _ h => by simp [h])
    interior := restrict_pair r e.supp hv
    matrix := hmat r.l
  },fun _ => rfl,hmat⟩

theorem Row.frame_test41 (r : Row) (hr : r.check = true)
    (hq : r.Quartic) (hm : r.Middle) {g G : PlaneH} (e : Frame g G)
    {s : ℝ} (hs₀ : (r.lo:ℝ) ≤ s) (hs₁ : s ≤ (r.hi:ℝ)) :
    TwoRows.Test (D g) (moment g G) (‖mix g G‖^2) (overlap g G) r.l s := by
  obtain ⟨h,_,hall⟩ := r.frame_blocks41 hr hq hm e
  have hl : 0 ≤ (r.l:ℝ) := by exact_mod_cast (r.ok hr).2.2.2.1
  intro t _
  refine ⟨h.W,h.Z,h.V,h.ends,h.inside hl hs₀ hs₁,?_⟩
  have hb := hall (2*(t*(1+(r.l:ℝ)/2)-1))
  rw [tilted_norm_real41] at hb
  convert hb using 1 <;> ring

theorem Row.frame_last41 (r : Row) (hr : r.check = true)
    (hq : r.Quartic) (hm : r.Middle)
    (hl : r.l = 0) (hlo : r.lo = 33/17) (hhi : r.hi = 67/33)
    {g G : PlaneH} (e : Frame g G) : TwoRows.Last (D g) (overlap g G) := by
  obtain ⟨h,hx,_⟩ := r.frame_blocks41 hr hq hm e
  refine ⟨h.W,?_,?_⟩
  · have hsum := h.mass.mul_left (11/50:ℝ)
    exact hasSum_le (fun i => mul_le_mul_of_nonneg_right
      (by rw [hx]; exact r.x_last hr (le_of_eq hlo.symm) _) (h.pos i)) hsum h.weighted
  · intro s hs₀ hs₁
    have hz : (r.l:ℝ) = 0 := by exact_mod_cast hl
    have ha : (r.lo:ℝ) ≤ s := by
      simpa only [hlo,Rat.cast_div,Rat.cast_ofNat] using hs₀
    have hb : s ≤ (r.hi:ℝ) := by
      simpa only [hhi,Rat.cast_div,Rat.cast_ofNat] using hs₁
    have he := h.inequality (le_of_eq hz.symm) ha hb
    simp only [hz,intercept,mul_zero,zero_mul,add_zero] at he
    nlinarith only [he]

end Hermite
end Strichartz.Free.Stability

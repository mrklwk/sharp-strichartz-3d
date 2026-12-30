module

public import Strichartz.HermiteSeries
import all Strichartz.HermiteSeries

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Assembly of the planar Table from the finite tests and Hermite
coordinate identities. The latter describe the tilted tensor, including
its constant coefficient. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Gauss

theorem off_support {f : Index → ℂ} (hf : supported f) {i : Index}
    (hi : ¬2 ≤ max i.1 i.2) : y f i = 0 := by
  by_cases h : i=(0,0)
  · simp [y,h]
  simp [y,h,hf i h (lt_of_not_ge hi)]

theorem restrict {f : Index → ℂ} (hf : supported f) {w : Index → ℝ} {a : ℝ}
    (h : HasSum w a) (hw : ∀ i, y f i = 0 → w i = 0) :
    HasSum (fun i : Idx => w i.val) a := by
  apply (Function.Injective.hasSum_iff (g:=fun i : Idx => i.val) Subtype.val_injective
    (f:=w) ?_).mpr h
  intro i hi
  exact hw i (off_support hf (fun h => hi ⟨⟨i,h⟩,rfl⟩))

theorem restrict_pair (r : Row) {f : Index → ℂ} (hf : supported f) {a : ℝ}
    (h : HasSum (r.pair f) a) :
    HasSum (fun t : Idx × Idx => r.pair f (t.1.val,t.2.val)) a := by
  let e := fun t : Idx × Idx => (t.1.val,t.2.val)
  have he : Function.Injective e := fun _ _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  apply (he.hasSum_iff (f:=r.pair f) ?_).mpr h
  intro i hi
  by_cases h₁ : 2 ≤ max i.1.1 i.1.2
  · have h₂ : ¬2 ≤ max i.2.1 i.2.2 := fun h => hi ⟨(⟨i.1,h₁⟩,⟨i.2,h⟩),rfl⟩
    simp [Row.pair,off_support hf h₂]
  simp [Row.pair,off_support hf h₁]

structure Coefficients (g G : PlaneH) (l : ℝ) where
  f : Index → ℂ
  supp : supported f
  mass : HasSum (y f) (1-overlap g G)
  vacuum : ‖f (0,0)‖^2 = overlap g G*(1+l/2)^2
  mix_sum : HasSum (fun i => 2*overlap g G*(1-p (i.1+i.2) i.2)*y f i) (‖mix g G‖^2)
  projection : HasSum (comp f) (‖tilted g G l‖^2)

def Analysis := ∀ (g G : PlaneH) (a : ℂ), ‖g‖ = 1 → Width a G →
  below g (overlap g G) → 489/2500 ≤ overlap g G →
  ∀ l : ℝ, 0 ≤ l → Nonempty (Coefficients g G l)

theorem Row.toBlock (r : Row) (hr : r.check=true) (hq : r.Quartic) (hm : r.Middle)
    {g G : PlaneH} (e : Coefficients g G r.l) :
    ∃ h : BlockData g G r.l r.lo r.hi, ∀ i, h.x i = r.x i.val := by
  have hx := (r.xy hr e.f e.mass.summable).hasSum
  have hz := (r.zy hr e.f e.mass.summable).hasSum
  have hv := (r.xyxy hr e.f e.mass.summable).hasSum
  have hmat := r.matrix hr hq hm e.f e.supp e.mass hz hv e.projection
  rw [e.vacuum,← mul_assoc] at hmat
  have hl : 0 ≤ (r.l:ℝ) := by exact_mod_cast (r.ok hr).2.2.2.1
  have hend (i : Index) : (1+(r.l:ℝ)/2)^2*r.z i = r.x i + ((r.l:ℝ)/2)^2*(1-p (i.1+i.2) i.2) := by
    rw [z,mul_div_cancel₀ _ (by positivity)]
  have hm' := restrict e.supp e.mass (fun _ h => h)
  have hx' := restrict e.supp hx (fun _ h => by simp [h])
  have hz' := restrict e.supp hz (fun _ h => by simp [h])
  have he' := restrict e.supp e.mix_sum (fun _ h => by simp [h])
  have hv' := restrict_pair r e.supp hv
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
    mass := hm'
    weighted := hx'
    endpoint_sum := hz'
    endpoint := fun i => hend i.val
    endpoint_geom := he'
    interior := hv'
    matrix := hmat
  },fun _ => rfl⟩

theorem table_of_finite (ha : Analysis) (hb : FiniteBlocks) : Table := by
  intro g G a hg hG hmax hm j hj
  obtain ⟨hl,hlow,hhigh⟩ := parameters j hj
  rw [←hl,←hlow,←hhigh]
  have hr := checked j hj
  have h₀ : 0 ≤ ((row j).l:ℝ) := by exact_mod_cast ((row j).ok hr).2.2.2.1
  obtain ⟨e⟩ := ha g G a hg hG hmax hm _ h₀
  obtain ⟨h,hx⟩ := (row j).toBlock hr (hb j hj).1 (hb j hj).2 e
  refine ⟨h,fun hj i => ?_⟩
  rw [hx]
  exact (row j).x_last hr (by subst j; norm_num [row,row10]) _

end Strichartz.Free.Stability.Hermite

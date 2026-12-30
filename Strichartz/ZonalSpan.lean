module

public import Strichartz.PacketEnergy
import all Strichartz.PacketEnergy

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Restriction to a fixed finite grid determines every polynomial packet test
through degree 27. -/
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Zonal

def Poly (f : R3 → ℝ) (d : ℕ) : Prop :=
  ∀ x v : R3, ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ t : ℝ, f (x+t • v) = p.eval t


private def space : Submodule ℝ (R3 → ℝ) where
  carrier := {f | Poly f 27}
  zero_mem' := fun x v => ⟨0,by simp,fun t => Polynomial.eval_zero.symm⟩
  add_mem' := by
    intro f g hf hg x v
    obtain ⟨p,hp,hf⟩ := (show Poly f 27 from hf) x v
    obtain ⟨q,hq,hg⟩ := (show Poly g 27 from hg) x v
    exact ⟨p+q,(Polynomial.natDegree_add_le p q).trans (max_le hp hq),
      fun t => by rw [Pi.add_apply,hf,hg,Polynomial.eval_add]⟩
  smul_mem' := by
    intro c f hf x v
    obtain ⟨p,hp,hf⟩ := (show Poly f 27 from hf) x v
    exact ⟨c • p,(Polynomial.natDegree_smul_le c p).trans hp,
      fun t => by rw [Pi.smul_apply,hf,Polynomial.eval_smul]⟩

def nodes (i : Fin 28) : ℝ := i.val

private theorem line_vanish {f : R3 → ℝ} (hf : Poly f 27)
    (x v : R3) (h : ∀ i : Fin 28, f (x+nodes i • v) = 0) (t : ℝ) :
    f (x+t • v) = 0 := by
  obtain ⟨p,hp,he⟩ := hf x v
  have hi : Function.Injective nodes := fun i j hij => Fin.ext (Nat.cast_injective hij)
  have hz := p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hi
    (fun i => (he _).symm.trans (h i)) (by rw [Fintype.card_fin]; omega)
  rw [he,hz,Polynomial.eval_zero]

def point (a b c : ℝ) : R3 := coord ((a,b),c)

private theorem shift_a (a b c : ℝ) :
    point 0 b c + a • point 1 0 0 = point a b c := by
  simp [point,coord,← WithLp.toLp_add,← WithLp.toLp_smul]

private theorem shift_b (a b c : ℝ) :
    point a 0 c + b • point 0 1 0 = point a b c := by
  simp [point,coord,← WithLp.toLp_add,← WithLp.toLp_smul]

private theorem shift_c (a b c : ℝ) :
    point a b 0 + c • point 0 0 1 = point a b c := by
  simp [point,coord,← WithLp.toLp_add,← WithLp.toLp_smul]

def grid : Finset R3 := by
  classical
  exact (univ : Finset (Fin 28 × Fin 28 × Fin 28)).image fun p =>
    point (nodes p.1) (nodes p.2.1) (nodes p.2.2)

theorem grid_card : grid.card ≤ 28^3 := by
  unfold grid
  exact card_image_le.trans (by simp)

theorem grid_vanish {f : R3 → ℝ} (hf : Poly f 27) (h : ∀ x ∈ grid, f x = 0) : f = 0 := by
  classical
  have ha (a : ℝ) (j k : Fin 28) : f (point a (nodes j) (nodes k)) = 0 := by
    rw [← shift_a]
    apply line_vanish hf _ _ _ a
    intro i
    rw [shift_a]
    exact h _ (mem_image.mpr ⟨(i,j,k),mem_univ _,rfl⟩)
  have hb (a b : ℝ) (k : Fin 28) : f (point a b (nodes k)) = 0 := by
    rw [← shift_b]
    apply line_vanish hf _ _ _ b
    intro j
    rw [shift_b]
    exact ha a j k
  have hc (a b c : ℝ) : f (point a b c) = 0 := by
    rw [← shift_c]
    apply line_vanish hf _ _ _ c
    intro k
    rw [shift_c]
    exact hb a b k
  funext x
  exact hc x.ofLp.1.ofLp.1 x.ofLp.1.ofLp.2 x.ofLp.2

private def restrict_grid : space →ₗ[ℝ] (grid → ℝ) where
  toFun f x := f.val x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem interpolate_grid :
    ∃ L : (grid → ℝ) →ₗ[ℝ] (R3 → ℝ), ∀ f : R3 → ℝ,
      Poly f 27 → L (fun i => f i.val) = f := by
  have hi : restrict_grid.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    have h : restrict_grid f = 0 := LinearMap.mem_ker.mp hf
    change f = 0
    exact Subtype.ext (grid_vanish f.property fun x hx => congrFun h ⟨x,hx⟩)
  obtain ⟨G,hG⟩ := LinearMap.exists_leftInverse_of_injective restrict_grid hi
  refine ⟨space.subtype.comp G,fun f hf => ?_⟩
  change ((G ∘ₗ restrict_grid) ⟨f,hf⟩).val = _
  rw [hG]
  rfl

theorem compress_grid (S : Finset R3) (z : R3 → ℂ) :
    ∃ b : R3 → ℂ, ∀ f : R3 → ℝ, Poly f 27 →
    ∑ x ∈ S, z x * (f x:ℂ) = ∑ x ∈ grid, b x * (f x:ℂ) := by
  classical
  obtain ⟨L,hL⟩ := interpolate_grid
  let e : R3 → grid → ℝ := fun x y => if y.val = x then 1 else 0
  refine ⟨fun i => ∑ x ∈ S, z x * ↑(L (e i) x),fun f hf => ?_⟩
  have hv : (fun i : grid => f i.val) = ∑ i : grid, f i.val • e i.val := by
    funext y
    simp [e,sum_apply]
  have h (x : R3) : f x = ∑ i : grid, f i.val * L (e i.val) x := by
    have he := congrFun (hL f hf) x
    rw [hv,map_sum] at he
    simpa only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] using he.symm
  rw [← sum_coe_sort grid]
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [h,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul]
  ring

theorem compress (S : Finset R3) (z : R3 → ℂ) :
    ∃ (T : Finset R3) (b : R3 → ℂ), T.card ≤ 28^3 ∧
      ∀ f : R3 → ℝ, Poly f 27 →
        ∑ x ∈ S, z x * (f x:ℂ) = ∑ x ∈ T, b x * (f x:ℂ) := by
  obtain ⟨b,hb⟩ := compress_grid S z
  exact ⟨grid,b,grid_card,hb⟩

end Strichartz.Free.Gauss.Zonal

module

public import Strichartz.BasisOrtho
import all Strichartz.BasisOrtho
public import Strichartz.BasisFrame
import all Strichartz.BasisFrame
public import Strichartz.HermiteFrame
import all Strichartz.HermiteFrame

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The occupied angular slots, indexed by two nonnegative circular degrees.
At a best Gaussian of positive overlap, the three low nonconstant
coefficients vanish by a normalized variation in the plane itself. -/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Projection.Schur (Mode twice)
open Stability (below overlap)

variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

def polar (i : ℕ × ℕ) :=
  (-1:ℂ)^(min i.1 i.2) • w.modes (Angular.place (Angular.cart.symm i))

theorem polar_tight : ProductL2.Tight w.polar := by
  intro x
  have hi : Function.Injective Angular.place := Function.LeftInverse.injective Angular.index_place
  have hs : HasSum (fun i : Angular.Energy => ‖⟪x,w.modes (Angular.place i)⟫_ℂ‖^2) (‖x‖^2) := by
    refine (hi.hasSum_iff (f := fun i => ‖⟪x,w.modes i⟫_ℂ‖^2) ?_).mpr (w.tight x)
    intro i h
    have hi' : i.2.1 = 0 ∧ i.2.2 = 1 := by
      by_contra hn
      exact h ⟨Angular.index i,Angular.place_index i hn⟩
    simp [modes,Angular.mode,hi']
  refine (Angular.cart.symm.hasSum_iff.mpr hs).congr_fun fun i => ?_
  simp [polar,inner_smul_right]

theorem polar_orth : Orthonormal ℂ w.polar := by
  have h : Orthonormal ℂ (fun i : Angular.Energy => w.modes (Angular.place i)) :=
    Angular.orthonormal_occupied _ _ w.norm
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · rw [polar,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact h.1 (Angular.cart.symm i)
  · have hne := Angular.cart.symm.injective.ne hij
    change ⟪w.polar i,w.polar j⟫_ℂ = 0
    rw [polar,polar,inner_smul_left,inner_smul_right,h.2 hne,mul_zero,mul_zero]

theorem polar_head : w.polar (0,0) = p := by
  change (-1:ℂ)^0 • w.modes (0,0,0) = p
  rw [pow_zero,one_smul,w.head]

theorem polar_vacuum (g : PlaneH) : ‖⟪w.polar (0,0),g⟫_ℂ‖^2 = overlap g p := by
  rw [w.polar_head,norm_inner_symm,overlap]

theorem polar_mass {g : PlaneH} (hg : ‖g‖ = 1) :
    HasSum (Stability.Hermite.y (fun i => ⟪w.polar i,g⟫_ℂ)) (1 - overlap g p) := by
  have hs := (w.polar_tight g).sub (hasSum_ite_eq ((0,0) : ℕ × ℕ) (overlap g p))
  rw [hg,one_pow] at hs
  refine hs.congr_fun fun i => ?_
  by_cases hi : i = (0,0)
  · subst i
    simp [Stability.Hermite.y,w.polar_head,overlap]
  · simp only [Stability.Hermite.y,hi,if_false,sub_zero]
    rw [norm_inner_symm]

include hp in
private theorem tangent_zero {g e : PlaneH} (hm : below g (overlap g p))
    (hpos : 0 < overlap g p) (he : ⟪p,e⟫_ℂ = 0) (ht : TangentForm p e) :
    ⟪e,g⟫_ℂ = 0 := by
  apply inner_eq_zero_symm.mp
  by_contra hn
  let c := ⟪g,p⟫_ℂ / ⟪g,e⟫_ℂ
  obtain ⟨r,h0,hw,hd⟩ := (ht.smul c).curve hp (by rw [inner_smul_right,he,mul_zero])
  have hx : IsLocalMax (fun t => ‖⟪g,r t⟫_ℂ‖^2) 0 := by
    filter_upwards [hw] with t h
    obtain ⟨A,hA⟩ := h
    rw [h0]
    exact hm hA
  have hder := ((hasDerivAt_const (0:ℝ) g).inner ℂ hd).norm_sq
  rw [inner_zero_left,add_zero,inner_smul_right,show c * ⟪g,e⟫_ℂ = ⟪g,p⟫_ℂ from
    div_mul_cancel₀ _ hn,h0,real_inner_self_eq_norm_sq] at hder
  exact (mul_pos (by norm_num : (0:ℝ) < 2) hpos).ne' (hx.hasDerivAt_eq_zero hder)

theorem polar_support {g : PlaneH} (hm : below g (overlap g p)) (hpos : 0 < overlap g p) :
    Stability.Hermite.supported (fun i => ⟪w.polar i,g⟫_ℂ) := by
  intro i hi hn
  let d : Mode := Angular.place (Angular.cart.symm i)
  have hd : twice d.1 d.2.1 = 2 := by
    rcases i with ⟨x,y⟩
    simp only [ne_eq,Prod.mk.injEq] at hi
    dsimp only at hn
    dsimp only [d,Angular.cart,Equiv.coe_fn_symm_mk,Angular.place,twice]
    split <;> dsimp only <;> split <;> omega
  have hz := tangent_zero (hp := hp) hm hpos (w.orthogonal hd) (w.tangent d hd)
  change ⟪(-1:ℂ)^min i.1 i.2 • w.modes d,g⟫_ℂ = 0
  rw [inner_smul_left,hz,mul_zero]

/-- The two phase factors cancel when the modes are indexed by circular
degrees. This is the unphased Cartesian sum used for tensor calculations. -/
theorem polar_mix (i : ℕ × ℕ) :
    w.polar i = Angular.mix w.basis (i.1+i.2) ⟨i.2,by omega⟩ := by
  have h : (Angular.place (Angular.cart.symm i)).1 = min i.1 i.2 := by
    dsimp only [Angular.place,Angular.cart,Equiv.coe_fn_symm_mk]
    split <;> dsimp only <;> omega
  rw [polar,modes,Angular.mode,if_neg (Angular.occupied _),Angular.index_place,h,
    smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
  rfl

end Strichartz.Free.Gauss.Signed.Coordinates

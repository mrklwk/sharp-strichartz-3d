module

public import Strichartz.BasisPairTensor
import all Strichartz.BasisPairTensor
public import Strichartz.HermiteRotation
import all Strichartz.HermiteRotation
public import Strichartz.SignPlaneReduction
import all Strichartz.SignPlaneReduction

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Passing from Cartesian indices to radial and signed angular indices.
At each energy the complex change of basis is a Krawtchouk matrix
with diagonal phases. The zero angular frequency has just one copy. -/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Angular
open Stability.Hermite
open Strichartz.Projection.Schur (Mode)

theorem rows (n : ℕ) (i j : Fin (n+1)) :
    ∑ r : Fin (n+1), R n i r * R n j r = if i=j then 1 else 0 := by
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun a b => R n a b
  have h : A.transpose * A = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ k : Fin (n+1), R n k a * R n k b = _
    rw [Fin.sum_univ_eq_sum_range (fun k => R n k a * R n k b),
      R_orth _ _ _ (Nat.le_of_lt_succ a.isLt)]
    simp only [← Fin.ext_iff, eq_comm (a := b)]
  have e := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => M i j)
    (mul_eq_one_comm.mp h)
  simpa only [Matrix.mul_apply,Matrix.one_apply,Matrix.transpose_apply,A,Matrix.of_apply] using e

theorem rotation (n : ℕ) (w : Fin (n+1) → ℂ) :
    ∑ r : Fin (n+1), ‖∑ i : Fin (n+1), (R n i r : ℂ) * w i‖^2 = ∑ i, ‖w i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul',
    map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_eq_single i]
  · have h := congrArg Complex.ofReal (rows n i i)
    simp only [if_true,Complex.ofReal_one,Complex.ofReal_sum,Complex.ofReal_mul] at h
    calc
      _ = (∑ r : Fin (n+1), (R n i r : ℂ) * (R n i r : ℂ)) * (conj (w i) * w i) := by
          rw [sum_mul]; exact sum_congr rfl fun r _ => by ring
      _ = _ := by rw [h,one_mul]
  · intro j _ hji
    have h := congrArg Complex.ofReal (rows n i j)
    simp only [if_neg (Ne.symm hji),Complex.ofReal_zero,Complex.ofReal_sum,Complex.ofReal_mul] at h
    calc
      _ = (∑ r : Fin (n+1), (R n i r : ℂ) * (R n j r : ℂ)) * (conj (w j) * w i) := by
          rw [sum_mul]; exact sum_congr rfl fun r _ => by ring
      _ = _ := by rw [h,zero_mul]
  · simp

abbrev Energy := Σ n : ℕ, Fin (n+1)

def cart : Energy ≃ ℕ × ℕ where
  toFun d := (d.1-d.2.val,d.2.val)
  invFun k := ⟨k.1+k.2,⟨k.2,by omega⟩⟩
  left_inv := by
    rintro ⟨n,⟨i,hi⟩⟩
    change (⟨n-i+i,⟨i,_⟩⟩ : Energy) = _
    have h : n-i+i = n := by omega
    simp [h]
    exact (Fin.heq_ext_iff (by omega)).mpr rfl
  right_inv := by rintro ⟨i,j⟩; simp

def place (d : Energy) : Mode :=
  let i := d.2.val
  if 2*i ≤ d.1 then (i,d.1-2*i,0) else (d.1-i,2*i-d.1,1)

def index (d : Mode) : Energy :=
  ⟨2*d.1+d.2.1,⟨if d.2.2 = 0 then d.1 else d.1+d.2.1,by split <;> omega⟩⟩

theorem place_index (d : Mode) (h : ¬(d.2.1 = 0 ∧ d.2.2 = 1)) :
    place (index d) = d := by
  rcases d with ⟨i,l,r⟩
  have hr : r = 0 ∨ r = 1 := by omega
  rcases hr with rfl | rfl
  · simp [index,place,show 2*i ≤ 2*i+l by omega]
  · have hl : 0 < l := by simp at h; omega
    simp [index,place,show ¬ 2*(i+l) ≤ 2*i+l by omega,
      show 2*i+l-(i+l) = i by omega,show 2*(i+l)-(2*i+l)=l by omega]

theorem occupied (d : Energy) : ¬((place d).2.1 = 0 ∧ (place d).2.2 = 1) := by
  unfold place
  dsimp only
  split <;> simp only <;> omega

theorem index_place (d : Energy) : index (place d) = d := by
  rcases d with ⟨n,⟨i,hi⟩⟩
  unfold place
  dsimp only
  split
  · simp [index,show 2*i+(n-2*i)=n by omega]
    exact (Fin.heq_ext_iff (by omega)).mpr rfl
  · simp [index,show 2*(n-i)+(2*i-n)=n by omega,show (n-i)+(2*i-n)=i by omega]
    exact (Fin.heq_ext_iff (by omega)).mpr rfl


variable (b : ℕ × ℕ → PlaneH)

def mix (n : ℕ) (r : Fin (n+1)) :=
  ∑ i : Fin (n+1), (R n i r : ℂ) • (Complex.I^i.val • b (n-i.val,i.val))

def mode (d : Mode) : PlaneH :=
  if d.2.1 = 0 ∧ d.2.2 = 1 then 0
  else (-1:ℂ)^d.1 • mix b (index d).1 (index d).2

theorem energy (x : PlaneH) (n : ℕ) :
    ∑ r : Fin (n+1), ‖⟪x,mix b n r⟫_ℂ‖^2 =
      ∑ i : Fin (n+1), ‖⟪x,b (cart ⟨n,i⟩)⟫_ℂ‖^2 := by
  simpa only [mix,inner_sum,inner_smul_right,cart,Equiv.coe_fn_mk,norm_mul,norm_pow,
    Complex.norm_I,one_pow,one_mul] using
    rotation n (fun i => Complex.I^i.val * ⟪x,b (n-i.val,i.val)⟫_ℂ)

theorem tight (hb : ProductL2.Tight b) : ProductL2.Tight (mode b) := by
  intro x
  have h := cart.hasSum_iff.mpr (hb x)
  have hs : HasSum (fun n => ∑ i : Fin (n+1), ‖⟪x,mix b n i⟫_ℂ‖^2) (‖x‖^2) := by
    apply h.sigma
    intro n
    rw [energy]
    exact hasSum_fintype _
  have ht : HasSum (fun d : Energy => ‖⟪x,mix b d.1 d.2⟫_ℂ‖^2) (‖x‖^2) := by
    refine hs.sigma_of_hasSum (fun _ => hasSum_fintype _) ?_
    rw [summable_sigma_of_nonneg (fun _ => sq_nonneg _)]
    exact ⟨fun _ => (hasSum_fintype _).summable, by simpa only [tsum_fintype] using hs.summable⟩
  have hi : Function.Injective place := Function.LeftInverse.injective index_place
  apply (hi.hasSum_iff (f := fun d => ‖⟪x,mode b d⟫_ℂ‖^2) ?_).mp
  · refine ht.congr_fun fun d => ?_
    simp [mode,occupied d,inner_smul_right]
    exact congrArg (fun e : Energy => ‖⟪x,mix b e.1 e.2⟫_ℂ‖) (index_place d)
  · intro d hd
    have hh : d.2.1 = 0 ∧ d.2.2 = 1 := by
      by_contra he
      exact hd ⟨index d,place_index d he⟩
    simp [mode,hh]

theorem head : mode b (0,0,0) = b (0,0) := by
  simp [mode,index,mix,R,K_first]

theorem vacant (i : ℕ) : mode b (i,0,1) = 0 := by simp [mode]

end Strichartz.Free.Gauss.Signed.Angular

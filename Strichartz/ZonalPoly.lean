module

public import Strichartz.ZonalHarmonic
import all Strichartz.ZonalHarmonic
public import Strichartz.ZonalSpan
import all Strichartz.ZonalSpan
public import Strichartz.PacketSpaceDegree
import all Strichartz.PacketSpaceDegree

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Degrees of the angular kernels and of each variable of the cubic kernel.
These estimates keep the interpolation grid independent of the input packet. -/
noncomputable section
open Finset Polynomial
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Zonal

variable {f g : R3 → ℝ} {d e : ℕ}

private theorem line_const (c : ℝ) (d : ℕ) : Poly (fun _ => c) d := by
  intro x v
  exact ⟨C c,by simp,fun t => (eval_C ..).symm⟩

private theorem line_le (h : Poly f d) (hd : d ≤ e) : Poly f e := by
  intro x v
  obtain ⟨p,hp,he⟩ := h x v
  exact ⟨p,hp.trans hd,he⟩

private theorem line_add (hf : Poly f d) (hg : Poly g d) : Poly (fun x => f x + g x) d := by
  intro x v
  obtain ⟨p,hp,hf⟩ := hf x v
  obtain ⟨q,hq,hg⟩ := hg x v
  exact ⟨p+q,natDegree_add_le_of_degree_le hp hq,fun t => by simp only [hf,hg,eval_add]⟩

private theorem line_sub (hf : Poly f d) (hg : Poly g d) : Poly (fun x => f x - g x) d := by
  intro x v
  obtain ⟨p,hp,hf⟩ := hf x v
  obtain ⟨q,hq,hg⟩ := hg x v
  exact ⟨p-q,(natDegree_sub_le _ _).trans (max_le hp hq),fun t => by simp only [hf,hg,eval_sub]⟩

private theorem line_mul (hf : Poly f d) (hg : Poly g e) : Poly (fun x => f x*g x) (d+e) := by
  intro x v
  obtain ⟨p,hp,hf⟩ := hf x v
  obtain ⟨q,hq,hg⟩ := hg x v
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun t => by simp only [hf,hg,eval_mul]⟩

private theorem line_pow (hf : Poly f d) (n : ℕ) : Poly (fun x => f x ^ n) (n*d) := by
  intro x v
  obtain ⟨p,hp,hf⟩ := hf x v
  exact ⟨p^n,natDegree_pow_le.trans (Nat.mul_le_mul_left n hp),fun t => by simp only [hf,eval_pow]⟩

private theorem line_scale (c : ℝ) (hf : Poly f d) : Poly (fun x => c * f x) d := by
  simpa only [Nat.zero_add] using line_mul (line_const c 0) hf

private theorem line_div (c : ℝ) (hf : Poly f d) : Poly (fun x => f x / c) d := by
  simpa only [div_eq_mul_inv,Nat.add_zero] using line_mul hf (line_const c⁻¹ 0)

private theorem line_sum {s : Finset ℕ} {F : ℕ → R3 → ℝ} (h : ∀ n ∈ s, Poly (F n) d) :
    Poly (∑ n ∈ s, F n) d :=
  sum_induction F (fun f => Poly f d) (fun _ _ => line_add) (line_const 0 d) h

private theorem line_dot (y : R3) : Poly (fun x => ⟪x,y⟫_ℝ) 1 := by
  intro x v
  refine ⟨C ⟪x,y⟫_ℝ + X*C ⟪v,y⟫_ℝ,?_,fun t => ?_⟩
  · exact natDegree_add_le_of_degree_le (by simp only [natDegree_C,zero_le_one])
      (natDegree_mul_le.trans (by simp only [natDegree_X,natDegree_C,add_zero,le_refl]))
  · simp only [inner_add_left,real_inner_smul_left,eval_add,eval_mul,eval_C,eval_X]

private theorem line_dot' (y : R3) : Poly (fun x => ⟪y,x⟫_ℝ) 1 := by
  simp only [real_inner_comm _ y]
  exact line_dot y

private theorem line_norm : Poly (fun x => ‖x‖^2) 2 := by
  intro x v
  refine ⟨C (‖x‖^2) + X*C (2*⟪x,v⟫_ℝ) + X^2*C (‖v‖^2),?_,fun t => ?_⟩
  · exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (by simp) (natDegree_mul_le.trans (by rw [natDegree_X,natDegree_C]; decide)))
      (natDegree_mul_le.trans (by rw [natDegree_X_pow,natDegree_C]))
  · simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm v x,
      eval_add,eval_mul,eval_C,eval_X,eval_pow]
    ring

theorem cancel_poly_le (D : ℕ) (hd : 2 ≤ D) (y : R3) :
    Poly (fun _ => 1) D ∧ Poly (fun x => ⟪x,y⟫_ℝ) D ∧ Poly (fun x => ‖x‖^2) D :=
  ⟨line_const _ _,line_le (line_dot y) (by omega),line_le line_norm hd⟩

theorem cancel_poly (y : R3) :
    Poly (fun _ => 1) 27 ∧ Poly (fun x => ⟪x,y⟫_ℝ) 27 ∧ Poly (fun x => ‖x‖^2) 27 :=
  cancel_poly_le 27 (by decide) y

private theorem radial_degree (n l : ℕ) (y : R3) (h : Poly (harmonic l y) l) :
    Poly (Z n l y) (2*n+l) := by
  rw [Nat.mul_comm]
  exact line_scale _ (line_mul (line_pow line_norm n) h)

private theorem harmonic_degree (d : ℕ) (y : R3) : Poly (harmonic d y) d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rw [rec_harmonic]
    refine line_sub (f := P d y) ?_ (line_sum fun n hn => ?_)
    · exact line_scale _ (line_le (line_pow (line_dot y) d) (by omega))
    · rw [mem_range] at hn
      exact line_le (radial_degree _ _ _ (ih (d-2*(n+1)) (by omega))) (by omega)

theorem Z_poly {D : ℕ} (n l : ℕ) (h : 2*n+l ≤ D) (y : R3) :
    Poly (fun x => Z n l x y) D := by
  have he (x : R3) : Z n l x y = Z n l y x := by
    rw [Z_apply,Z_apply,harmonic_comm]
    ring
  simp only [he]
  exact line_le (radial_degree _ _ _ (harmonic_degree l y)) h

private theorem kernel_poly {D : ℕ} {d : ℕ} (h : d ≤ D) (hf : Poly f 1) (hg : Poly g 2) :
    Poly (fun x => ∑ j ∈ range (d/2+1),
      ((3/10*f x)^(d-2*j)/((d-2*j).factorial:ℝ))*(g x^j/(j.factorial:ℝ)^2)) D := by
  let F (j : ℕ) (x : R3) :=
    ((3/10*f x)^(d-2*j)/((d-2*j).factorial:ℝ))*(g x^j/(j.factorial:ℝ)^2)
  suffices Poly (∑ j ∈ range (d/2+1), F j) D by
    convert this using 1
    ext x
    simp only [Finset.sum_apply,F]
  refine line_sum fun j hj => ?_
  rw [mem_range] at hj
  exact line_le (line_mul (line_div _ (line_pow (line_scale (3/10) hf) (d-2*j)))
    (line_div _ (line_pow hg j))) (by omega)

theorem block_poly {D : ℕ} (d : ℕ) (h : d ≤ D) (x y : R3) :
    Poly (fun z => Cubic.block z x y d) D ∧ Poly (fun z => Cubic.block x z y d) D ∧
    Poly (fun z => Cubic.block x y z d) D := by
  have ha : Poly (fun z => ⟪x,z+y⟫_ℝ) 1 := by
    simp only [inner_add_right]
    exact line_add (line_dot' x) (line_const _ _)
  have hb : Poly (fun z => ⟪x,y+z⟫_ℝ) 1 := by
    simp only [inner_add_right]
    exact line_add (line_const _ _) (line_dot' x)
  refine ⟨kernel_poly h (line_dot (x+y)) ?_,kernel_poly h ha ?_,kernel_poly h hb ?_⟩
  · exact line_mul (line_div 10 line_norm) (line_const _ 0)
  · exact line_scale _ (line_div 10 (line_sub (line_add line_norm (line_const _ _))
      (line_scale 3 (line_le (line_dot y) (by decide)))))
  · exact line_scale _ (line_div 10 (line_sub (line_add (line_const _ _) line_norm)
      (line_scale 3 (line_le (line_dot' y) (by decide)))))

end Strichartz.Free.Gauss.Zonal

module

public import Strichartz.PacketSpaceFourth
import all Strichartz.PacketSpaceFourth
public import Strichartz.PacketPolynomial
import all Strichartz.PacketPolynomial

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A direct factorization of the first surviving cubic kernel. In the
Gram kernel of the output factors the mixed trace terms cancel. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Fourth
open Tensor

abbrev I := Fin 3 × Fin 3
abbrev K := I × I
def ip {ι : Type} [Fintype ι] (a b : ι → ℝ) := ∑ i, a i*b i
def pair {ι : Type} (a b : ι → ℝ) (i : ι × ι) := a i.1 * b i.2
def δ (i : I) : ℝ := if i.1 = i.2 then 1 else 0
def vec (t u : R3) := pair (xyz t) (xyz u)
def inp (t u : R3) := pair (vec t u) (vec t u)
def out (r : R3) : K → ℝ :=
  let a := vec r r
  (81:ℝ) • pair a a - (54*‖r‖^2 : ℝ) • pair a δ -
    (54*‖r‖^2 : ℝ) • pair δ a + (9*‖r‖^4 : ℝ) • pair δ δ

section
variable {ι : Type} [Fintype ι] (a b c d : ι → ℝ)
theorem comm : ip a b = ip b a := by simp [ip,mul_comm]
theorem add : ip (a+b) c = ip a c + ip b c := by simp [ip,add_mul,sum_add_distrib]
theorem sub : ip (a-b) c = ip a c - ip b c := by simp [ip,sub_mul,sum_sub_distrib]
theorem smul (x : ℝ) : ip (x • a) b = x * ip a b := by simp [ip,mul_sum,mul_assoc]
theorem paired : ip (pair a b) (pair c d) = ip a c * ip b d := by
  simp only [ip,pair,Fintype.sum_prod_type,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
end

theorem vec_vec (r s t u : R3) : ip (vec r s) (vec t u) = ⟪r,t⟫_ℝ * ⟪s,u⟫_ℝ := by
  rw [vec,vec,paired,← dot,← dot]; rfl

theorem delta_vec (t u : R3) : ip δ (vec t u) = ⟪t,u⟫_ℝ := by
  rw [← dot]
  simp [ip,δ,vec,pair,Fintype.sum_prod_type]

theorem vec_delta (t u : R3) : ip (vec t u) δ = ⟪t,u⟫_ℝ :=
  (comm _ _).trans (delta_vec t u)

theorem delta_delta : ip δ δ = 3 := by simp [ip,δ,Fintype.sum_prod_type]

theorem ii (t u r s : R3) : ip (inp t u) (inp r s) = ⟪t,r⟫_ℝ^2 * ⟪u,s⟫_ℝ^2 := by
  rw [inp,inp,paired,vec_vec]; ring

theorem oi (r t u : R3) : ip (out r) (inp t u) = 40000 * Cubic.fourth r t u := by
  simp only [out,inp,add,sub,smul,paired,vec_vec,delta_vec,Cubic.fourth]
  ring

theorem oo (r s : R3) :
    ip (out r) (out s) = 6561*⟪r,s⟫_ℝ^4 + 2187*((‖r‖^2)^2*(‖s‖^2)^2) := by
  have ha (a b c : K → ℝ) : ip a (b+c) = ip a b + ip a c := by
    rw [comm,add,comm b,comm c]
  have hs (a b c : K → ℝ) : ip a (b-c) = ip a b - ip a c := by
    rw [comm,sub,comm b,comm c]
  have hm (a b : K → ℝ) (x : ℝ) : ip a (x • b) = x * ip a b := by
    rw [comm,smul,comm]
  simp only [out,add,sub,smul,ha,hs,hm,paired,vec_vec,delta_vec,vec_delta,
    delta_delta,real_inner_self_eq_norm_sq]
  ring

end Strichartz.Free.Gauss.Fourth

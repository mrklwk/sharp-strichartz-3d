module

public import Strichartz.RatCauchy
import all Strichartz.RatCauchy

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The signed cubic and its angular Gram kernels on integer nodes. -/
open Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.RatTest
open Zonal Tensor

abbrev X := Fin 28 × Fin 28 × Fin 28

def coords (x : X) : Fin 3 → ℚ := ![x.1.val,x.2.1.val,x.2.2.val]
def dotQ (x y : X) : ℚ := ∑ i, coords x i * coords y i
def len (x : X) := dotQ x x

def rowQ (d : ℕ) (x y z : X) : ℚ :=
  ∑ j ∈ range (d/2+1),
    ((3/10 * (dotQ z x + dotQ z y))^(d-2*j) / ((d-2*j).factorial:ℚ)) *
    (((len z/10)*((len x+len y-3*dotQ x y)/10))^j / (j.factorial:ℚ)^2)

def core : Cube X := fun x y z => ∑ d ∈ range 28, rowQ d x y z

def scaleQ : ℕ → ℕ → ℚ
  | 0,_ => 1
  | n+1,l => scaleQ n l / (4 * ((4*(n+1:ℕ)+4*(l:ℚ)+2)*(n+1:ℕ)))

def harmQ (d : ℕ) (x y : X) : ℚ :=
  (1/2:ℚ)^d / (d.factorial:ℚ) * (dotQ y x)^d -
    ∑ n ∈ range (d/2),
      if _ : 2*(n+1) ≤ d then
        scaleQ (n+1) (d-2*(n+1)) * len x^(n+1) *
        (len y^(n+1) * harmQ (d-2*(n+1)) x y)
      else 0
termination_by d
decreasing_by omega

def atom (p : Cost.Index) (x y : X) :=
  scaleQ p.1 p.2 * len x^p.1 * (len y^p.1 * harmQ p.2 x y)

def basisSet (i : ℕ) :=
  (support 27).filter fun p => Cost.group p = Cost.Data.atKey (i%100)

def oneK (i : ℕ) (x y : X) := ∑ p ∈ basisSet i, atom p x y
def bagK (s : List ℕ) (x y : X) := (s.map fun i => oneK i x y).sum

noncomputable section

def node (x : X) := coord (((x.1.val:ℝ),(x.2.1.val:ℝ)),(x.2.2.val:ℝ))

theorem node_inj : Function.Injective node := by
  rintro ⟨i,j,k⟩ ⟨l,m,n⟩ h
  have ha : (i.val:ℝ) = (l.val:ℝ) := congrArg (fun x : R3 => x.ofLp.1.ofLp.1) h
  have hb : (j.val:ℝ) = (m.val:ℝ) := congrArg (fun x : R3 => x.ofLp.1.ofLp.2) h
  have hc : (k.val:ℝ) = (n.val:ℝ) := congrArg (fun x : R3 => x.ofLp.2) h
  rw [show i = l from Fin.ext (Nat.cast_injective ha),
      show j = m from Fin.ext (Nat.cast_injective hb),
      show k = n from Fin.ext (Nat.cast_injective hc)]

theorem on_grid {M : Type} [AddCommMonoid M] (f : R3 → M) :
    (∑ x ∈ grid, f x) = ∑ i : X, f (node i) := by
  classical
  exact sum_image (f := f) (s := univ) (g := node) node_inj.injOn

theorem coords_real (x : X) (i : Fin 3) :
    (coords x i : ℝ) = xyz (node x) i := by
  fin_cases i <;> simp [coords,xyz,node,coord]

theorem dot_real (x y : X) : (dotQ x y : ℝ) = ⟪node x,node y⟫_ℝ := by
  simp only [dotQ,Rat.cast_sum,Rat.cast_mul,coords_real,dot]

theorem len_real (x : X) : (len x:ℝ) = R (node x) := by
  rw [len,dot_real,real_inner_self_eq_norm_sq,R]

theorem row_real (d : ℕ) (x y z : X) :
    (rowQ d x y z:ℝ) = Cubic.block (node z) (node x) (node y) d := by
  simp only [rowQ,Cubic.block,Cubic.seriesBlock,tripleRadial,inner_add_right,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_pow,
    Rat.cast_natCast,dot_real,len_real,R]
  push_cast; rfl

theorem scale_real (n l : ℕ) : (scaleQ n l:ℝ) = beta n l := by
  induction n with
  | zero => simp [scaleQ,beta]
  | succ n ih => rw [scaleQ,beta,eig]; push_cast; rw [ih]

theorem harm_real (d : ℕ) (x y : X) :
    (harmQ d x y:ℝ) = Zonal.harmonic d (node x) (node y) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rw [harmQ,rec_harmonic,Pi.sub_apply,Finset.sum_apply,Rat.cast_sub,Rat.cast_sum]
    congr 1
    · simp only [P,g,Pi.smul_apply,smul_eq_mul,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,
        Rat.cast_natCast,dot_real]
      push_cast; rfl
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    rw [dif_pos (show 2*(n+1) ≤ d by omega),Z_apply]
    simp only [Rat.cast_mul,Rat.cast_pow,len_real,scale_real,ih (d-2*(n+1)) (by omega)]

theorem atom_real (p : Cost.Index) (x y : X) :
    (atom p x y : ℝ) = Z p.1 p.2 (node x) (node y) := by
  simp only [atom,Rat.cast_mul,Rat.cast_pow,len_real,scale_real,harm_real,Z_apply]

end
end Strichartz.Free.Gauss.RatTest

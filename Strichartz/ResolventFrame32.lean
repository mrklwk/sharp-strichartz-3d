module

public import Strichartz.Resolvent32
import all Strichartz.Resolvent32

@[expose] public section


/-! A rank-one certificate for a weighted finite orthogonal frame.
Only matrix-vector products are needed for the candidate certificate. -/
noncomputable section
namespace Strichartz.Resolvent32
open Finset
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

def eval (F : κ → ι → ℝ) (x : ι → ℝ) (i : κ) : ℝ := ∑ j, F i j*x j

def energy (p c : κ → ℝ) (F : κ → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, p i*c i*(eval F x i)^2

def gram (p c : κ → ℝ) (F : κ → ι → ℝ) (j k : ι) : ℝ :=
  ∑ i, p i*c i*F i j*F i k

def matrix (s : ℝ) (d : ι → ℝ) (p c : κ → ℝ) (F : κ → ι → ℝ)
    (j k : ι) : ℝ := (if j=k then s*d j else 0)-gram p c F j k

theorem gram_form (p c : κ → ℝ) (F : κ → ι → ℝ) (x : ι → ℝ) :
    form (gram p c F) x x=energy p c F x := by
  unfold form gram energy eval
  simp only [sq,sum_mul,mul_sum]
  calc
    _ = ∑ j, ∑ i, ∑ k, p i*c i*F i j*F i k*x j*x k := by
      apply sum_congr rfl
      intros; rw [sum_comm]
    _ = ∑ i, ∑ j, ∑ k, p i*c i*F i j*F i k*x j*x k := by rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intros; ring

theorem frame_of_orth (d : ι → ℝ) (p : κ → ℝ) (F : κ → ι → ℝ) (N : ℝ)
    (ho : ∀ j k, (∑ i, p i*F i j*F i k)=if j=k then N*d j else 0)
    (x : ι → ℝ) : energy p (fun _ => 1) F x=N*dot d x x := by
  rw [←gram_form]
  have he : gram p (fun _ => 1) F = fun j k => if j=k then N*d j else 0 := by
    funext j k
    simpa only [gram,mul_one] using ho j k
  rw [he]
  simp only [form,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,dot,mul_sum]
  apply sum_congr rfl
  intros; ring

theorem matrix_symm (s : ℝ) (d : ι → ℝ) (p c : κ → ℝ)
    (F : κ → ι → ℝ) (j k : ι) : matrix s d p c F j k=matrix s d p c F k j := by
  unfold matrix gram
  by_cases h : j=k
  · subst k; rfl
  · simp only [if_neg h,if_neg (Ne.symm h),zero_sub]
    congr 1
    apply sum_congr rfl
    intros; ring

theorem matrix_form (s : ℝ) (d : ι → ℝ) (p c : κ → ℝ)
    (F : κ → ι → ℝ) (x : ι → ℝ) :
    form (matrix s d p c F) x x=s*dot d x x-energy p c F x := by
  have hd : form (fun j k => if j=k then s*d j else 0) x x=s*dot d x x := by
    simp only [form,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,dot,mul_sum]
    apply sum_congr rfl
    intros; ring
  calc
    _ = form (fun j k => if j=k then s*d j else 0) x x-form (gram p c F) x x := by
      simp only [form,matrix,sub_mul,sum_sub_distrib]
    _ = _ := by rw [hd,gram_form]

theorem frame_bound (d : ι → ℝ) (p c : κ → ℝ) (F : κ → ι → ℝ)
    (hp : ∀ i, 0≤p i) {N q : ℝ}
    (hframe : ∀ x, energy p (fun _ => 1) F x=N*dot d x x)
    (hc : ∀ i, c i≤q) (x : ι → ℝ) : energy p c F x≤q*N*dot d x x := by
  calc
    _ ≤ q*energy p (fun _ => 1) F x := by
      unfold energy
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_right (hc i)
        (mul_nonneg (hp i) (sq_nonneg (eval F x i)))
      nlinarith only [h]
    _ = _ := by rw [hframe]; ring

theorem frame_rank_one (d : ι → ℝ) (p c : κ → ℝ) (F : κ → ι → ℝ)
    (u v r : ι → ℝ) (hd : ∀ j, 0≤d j) (hp : ∀ i, 0≤p i)
    {N M q ρ τ : ℝ}
    (hframe : ∀ x, energy p (fun _ => 1) F x=N*dot d x x)
    (hc : ∀ i, c i≤q) (hgap : 0<(M-q)*N) (hτ : 0≤τ)
    (hAv : ∀ j, (∑ k, matrix (M*N) d p c F j k*v k)=d j*(u j-r j))
    (hr : dot d r r≤((M-q)*N)*ρ)
    (hcert : τ*(2*dot d u v-form (matrix (M*N) d p c F) v v+ρ)≤1) :
    ∀ x, energy p c F x+τ*(dot d u x)^2≤M*N*dot d x x := by
  have hg (x : ι → ℝ) : ((M-q)*N)*dot d x x≤form (matrix (M*N) d p c F) x x := by
    rw [matrix_form]
    have h := frame_bound d p c F hp hframe hc x
    nlinarith only [h]
  have h := rank_one (matrix (M*N) d p c F) d u v r hd
    (matrix_symm _ _ _ _ _) hgap hτ hg hAv hr hcert
  intro x
  have hx := h x
  rw [matrix_form] at hx
  linarith only [hx]

theorem matrix_apply (s : ℝ) (d : ι → ℝ) (p c : κ → ℝ)
    (F : κ → ι → ℝ) (v : ι → ℝ) (j : ι) :
    (∑ k, matrix s d p c F j k*v k)=
      s*d j*v j-∑ i, p i*c i*F i j*eval F v i := by
  simp only [matrix,sub_mul,sum_sub_distrib,ite_mul,zero_mul,
    sum_ite_eq,mem_univ,if_true]
  congr 1
  simp only [gram,eval,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intros; ring

theorem frame_vector (d : ι → ℝ) (p c : κ → ℝ) (F : κ → ι → ℝ)
    (u v r : ι → ℝ) (hd : ∀ j, 0≤d j) (hp : ∀ i, 0≤p i)
    {N M q ρ τ : ℝ}
    (hframe : ∀ x, energy p (fun _ => 1) F x=N*dot d x x)
    (hc : ∀ i, c i≤q) (hgap : 0<(M-q)*N) (hτ : 0≤τ)
    (hAv : ∀ j, M*N*d j*v j-(∑ i, p i*c i*F i j*eval F v i)=d j*(u j-r j))
    (hr : dot d r r≤((M-q)*N)*ρ)
    (hcert : τ*(dot d u v+dot d r v+ρ)≤1) :
    ∀ x, energy p c F x+τ*(dot d u x)^2≤M*N*dot d x x := by
  have ha : ∀ j, (∑ k, matrix (M*N) d p c F j k*v k)=d j*(u j-r j) := by
    intro j
    rw [matrix_apply]
    exact hAv j
  apply frame_rank_one d p c F u v r hd hp hframe hc hgap hτ ha hr
  rw [form_vector _ d u v r ha v]
  linarith only [hcert]

#print axioms frame_rank_one
end Strichartz.Resolvent32

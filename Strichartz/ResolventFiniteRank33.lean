module

public import Strichartz.ResolventFrame32
import all Strichartz.ResolventFrame32

@[expose] public section


/-! A residual certificate for any finite number of exceptional rows.
The remaining positivity condition lives on the exceptional indices. -/
noncomputable section
namespace Strichartz.Resolvent33
open Finset Strichartz.Resolvent32
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def mix (c : κ → ℝ) (U : κ → ι → ℝ) (z : κ → ℝ) (i : ι) : ℝ :=
  ∑ k, c k*z k*U k i

theorem mix_dot (w : ι → ℝ) (c : κ → ℝ) (U : κ → ι → ℝ)
    (z : κ → ℝ) (x : ι → ℝ) :
    dot w (mix c U z) x=dot c z (fun k => dot w (U k) x) := by
  unfold dot mix
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intros; ring

theorem mix_residual (A : ι → ι → ℝ) (w : ι → ℝ)
    (c : κ → ℝ) (U V R : κ → ι → ℝ)
    (h : ∀ k i, (∑ j, A i j*V k j)=w i*(U k i-R k i))
    (z : κ → ℝ) (i : ι) :
    (∑ j, A i j*mix c V z j)=w i*(mix c U z i-mix c R z i) := by
  unfold mix
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ k, c k*z k*(∑ j, A i j*V k j) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intros; ring
    _ = _ := by
      simp only [h,mul_sub,sum_sub_distrib,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem finite_rank (A : ι → ι → ℝ) (w : ι → ℝ)
    (c : κ → ℝ) (U V R : κ → ι → ℝ) (ρ : (κ → ℝ) → ℝ)
    (hw : ∀ i, 0≤w i) (hA : ∀ i j, A i j=A j i)
    {γ : ℝ} (hγ : 0<γ)
    (hgap : ∀ x, γ*dot w x x≤form A x x)
    (hAv : ∀ k i, (∑ j, A i j*V k j)=w i*(U k i-R k i))
    (hr : ∀ z, dot w (mix c R z) (mix c R z)≤γ*ρ z)
    (hc : ∀ z,
      dot w (mix c U z) (mix c V z)+dot w (mix c R z) (mix c V z)+ρ z≤dot c z z) :
    ∀ x, (∑ k, c k*(dot w (U k) x)^2)≤form A x x := by
  intro x
  let z := fun k => dot w (U k) x
  let v := mix c V z
  let r := mix c R z
  let u := mix c U z
  have hv : ∀ i, (∑ j, A i j*v j)=w i*(u i-r i) :=
    mix_residual A w c U V R hAv z
  have hg := hgap (fun i => x i-v i)
  have hy := weighted_young w r (fun i => x i-v i) hw hγ (t:=1) (hr z)
  have hs := form_shift A hA x v 1
  have hxv := form_vector A w u v r hv x
  have hvv := form_vector A w u v r hv v
  have hz : dot w r (fun i => x i-v i)=dot w r x-dot w r v := by
    simp only [dot,mul_sub,sum_sub_distrib]
  have hu : dot w u x=dot c z z := mix_dot w c U z x
  have he : (∑ k, c k*(dot w (U k) x)^2)=dot c z z := by
    simp only [dot,z,sq,mul_assoc]
  simp only [one_mul,one_pow] at hs hy
  rw [hs,hxv,hvv] at hg
  rw [hz] at hy
  rw [hu] at hg
  rw [he]
  have hh := hc z
  change dot w u v+dot w r v+ρ z≤dot c z z at hh
  linarith only [hg,hy,hh]

def cross (w : ι → ℝ) (c : κ → ℝ) (U V : κ → ι → ℝ) (k l : κ) : ℝ :=
  c k*c l*dot w (U k) (V l)

theorem cross_form (w : ι → ℝ) (c : κ → ℝ) (U V : κ → ι → ℝ) (z : κ → ℝ) :
    form (cross w c U V) z z=dot w (mix c U z) (mix c V z) := by
  unfold form cross dot mix
  simp only [sum_mul,mul_sum]
  calc
    _ = ∑ k, ∑ i, ∑ l, c k*c l*(w i*U k i*V l i)*z k*z l := by
      apply sum_congr rfl
      intros; rw [sum_comm]
    _ = ∑ i, ∑ k, ∑ l, c k*c l*(w i*U k i*V l i)*z k*z l := by rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intros; ring

def reduced [DecidableEq κ] (γ : ℝ) (w : ι → ℝ) (c : κ → ℝ)
    (U V R : κ → ι → ℝ) (k l : κ) : ℝ :=
  (if k=l then c k else 0)-cross w c U V k l-cross w c R V k l-cross w c R R k l/γ

theorem reduced_form [DecidableEq κ] (γ : ℝ) (w : ι → ℝ) (c : κ → ℝ)
    (U V R : κ → ι → ℝ) (z : κ → ℝ) :
    form (reduced γ w c U V R) z z=dot c z z-
      dot w (mix c U z) (mix c V z)-dot w (mix c R z) (mix c V z)-
      dot w (mix c R z) (mix c R z)/γ := by
  have hd : form (fun k l => if k=l then c k else 0) z z=dot c z z := by
    simp only [form,dot,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  calc
    _ = form (fun k l => if k=l then c k else 0) z z-
        form (cross w c U V) z z-form (cross w c R V) z z-
        form (cross w c R R) z z/γ := by
      simp only [form,reduced,sub_mul,sum_sub_distrib,div_mul_eq_mul_div,←sum_div]
    _ = _ := by rw [hd,cross_form,cross_form,cross_form]

theorem finite_rank_of_reduced [DecidableEq κ]
    (A : ι → ι → ℝ) (w : ι → ℝ) (c : κ → ℝ) (U V R : κ → ι → ℝ)
    (hw : ∀ i,0≤w i) (hA : ∀ i j,A i j=A j i) {γ : ℝ} (hγ : 0<γ)
    (hgap : ∀ x,γ*dot w x x≤form A x x)
    (hAv : ∀ k i,(∑ j,A i j*V k j)=w i*(U k i-R k i))
    (hsmall : ∀ z,0≤form (reduced γ w c U V R) z z) :
    ∀ x,(∑ k,c k*(dot w (U k) x)^2)≤form A x x := by
  apply finite_rank A w c U V R
    (fun z => dot w (mix c R z) (mix c R z)/γ) hw hA hγ hgap hAv
  · intro z
    have he : γ*(dot w (mix c R z) (mix c R z)/γ)=dot w (mix c R z) (mix c R z) := by
      field_simp
    rw [he]
  · intro z
    have h := hsmall z
    rw [reduced_form] at h
    linarith only [h]

theorem frame_finite_rank [DecidableEq ι] [DecidableEq κ]
    {η : Type*} [Fintype η] (d : ι → ℝ) (p b : η → ℝ) (F : η → ι → ℝ)
    (c : κ → ℝ) (U V R : κ → ι → ℝ)
    (hd : ∀ j,0≤d j) (hp : ∀ i,0≤p i) {N M q : ℝ}
    (hframe : ∀ x,energy p (fun _ => 1) F x=N*dot d x x)
    (hb : ∀ i,b i≤q) (hgap : 0<(M-q)*N)
    (hAv : ∀ k j,M*N*d j*V k j-
      (∑ i,p i*b i*F i j*eval F (V k) i)=d j*(U k j-R k j))
    (hsmall : ∀ z,0≤form (reduced ((M-q)*N) d c U V R) z z) :
    ∀ x,energy p b F x+(∑ k,c k*(dot d (U k) x)^2)≤M*N*dot d x x := by
  have hg (x : ι → ℝ) : ((M-q)*N)*dot d x x≤form (matrix (M*N) d p b F) x x := by
    rw [matrix_form]
    have h := frame_bound d p b F hp hframe hb x
    nlinarith only [h]
  have ha : ∀ k j,(∑ l,matrix (M*N) d p b F j l*V k l)=d j*(U k j-R k j) := by
    intro k j
    rw [matrix_apply]
    exact hAv k j
  have h := finite_rank_of_reduced (matrix (M*N) d p b F) d c U V R hd
    (matrix_symm _ _ _ _ _) hgap hg ha hsmall
  intro x
  have hx := h x
  rw [matrix_form] at hx
  linarith only [hx]

#print axioms finite_rank
#print axioms frame_finite_rank
end Strichartz.Resolvent33

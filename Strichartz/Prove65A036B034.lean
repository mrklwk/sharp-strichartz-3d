module

public import Strichartz.CoreBridge64
import all Strichartz.CoreBridge64
public import Strichartz.Fast65A036B034
import all Strichartz.Fast65A036B034
public import Strichartz.LocalReflection44
import all Strichartz.LocalReflection44
public import Strichartz.Finite38CertificateSupport
import all Strichartz.Finite38CertificateSupport
public import Strichartz.Endpoint65
import all Strichartz.Endpoint65

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

attribute [local instance 2400] Strichartz.Mixed65.grid
namespace Strichartz.Med.Scalar64.Row0_36_34
open Finset Free.Stability.Hermite
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33 Strichartz.Med.Local44
open Strichartz.Med.Local55
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable def full (i j : ℕ) : ℕ := delta (Finite30.fastCost (row 0) 36 34 i j)

theorem product_box (v w : ℕ → ℕ → ℤ) :
    ipair 36 34 A (fun i => v i.1 i.2) (fun i => w i.1 i.2) =
      Medium.total 37 (fun i => Medium.total 35 (fun j =>
        (weighted i j:ℤ)*v i j*w i j)) := by
  simpa only [ipair,A] using (sum_box 36 34
    (fun i j => (weighted i j:ℤ)*v i j*w i j))

theorem hM : 0<M := by decide +kernel

theorem hB : 0<B := by decide +kernel

theorem ha : ∀ i,0<A i := by decide +kernel

theorem hd : ∀ i : Y,B*Resolvent32.p 36 34 i≤A i*di i := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel

theorem hb : ∀ e,0<β e := by decide +kernel

theorem hb₀ : 0<β₀ := by decide +kernel

theorem hq : ∀ e,q e*β e≤B*m e := by decide +kernel

theorem hq₀ : q₀*β₀≤B*m₀ := by decide +kernel

theorem hmass₀ : m₀=∑ i : Y,Resolvent32.p 36 34 i*χ₀ i := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel

theorem hmass : ∀ e,m e=∑ i : Y,Resolvent32.p 36 34 i*χ e i := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel

theorem grouped₀ : ∀ i,χ₀ i≠0 → rep₀=i ∨ rep₀=reflection 36 34 i := by decide +kernel

theorem grouped : ∀ e i,χ e i≠0 → rep e=i ∨ rep e=reflection 36 34 i := by decide +kernel

theorem features₀ : ∀ i r,χ₀ i≠0 → f 36 34 i r=f 36 34 rep₀ r := by
  intro i r hi
  rcases grouped₀ i hi with h | h
  · rw [h]
  · rw [h,feature_reflection]

theorem features : ∀ e i r,χ e i≠0 → f 36 34 i r=f 36 34 (rep e) r := by
  intro e i r hi
  rcases grouped e i hi with h | h
  · rw [h]
  · rw [h,feature_reflection]

theorem split : ∀ i : Y,di i+full i.1 i.2=mass+q₀*χ₀ i+∑ e,q e*χ e i := by decide +kernel

theorem weights_positive : tests 36 34 (Finite30.fastCost (row 0) 36 34)=true := Strichartz.Short65.test_pos _ _ (by decide +kernel)

theorem trace : 8*(∑ e,tr e)≤7*B := by decide +kernel

theorem main_residual : ∀ i : Y,H i=(M:ℤ)*χ₀ i+(∑ e,P e*χ e i)-
    integerOp 36 34 field₀ i.1 i.2  := by
  intro i
  have hs : (∑ e : E, P e*χ e i) = (Strichartz.Core64.total 4 (fun e => ps.get e * (if group i=e+1 then 1 else 0))) := by
    simp only [P, χ, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Strichartz.CoreBridge64.sum_fin_total 4 (fun e : Nat => ps.get e * (if group i=e+1 then (1:Int) else 0))
  rw [hs]
  exact core_main_residual i


theorem main_norm : ipair 36 34 A H H=(1839163393154108899095192094128718331259028019800:ℤ) :=
  (product_box hval hval).trans main_norm_checked

theorem cost : ipair 36 34 A H H+(∑ e,(err e:ℤ))≤(M:ℤ)^2*β₀+∑ e,(β e:ℤ)*P e^2 := by
  rw [main_norm]
  decide +kernel

theorem norm_0 : ipair 36 34 A (G ⟨0,by decide⟩) (G ⟨0,by decide⟩)=(35987443502926184841235520764102371794310416282832500270326853333264:ℤ) :=
  (product_box (gval ⟨0,by decide⟩) (gval ⟨0,by decide⟩)).trans norm_checked_0

theorem cross_0 : ipair 36 34 A (G ⟨0,by decide⟩) H=(1729064186269498660692018155679178773426736643703908378944:ℤ) :=
  (product_box (gval ⟨0,by decide⟩) hval).trans cross_checked_0

theorem trace_0 : (B:ℤ)*ipair 36 34 A (G ⟨0,by decide⟩) (G ⟨0,by decide⟩)≤(tr ⟨0,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨0,by decide⟩) := by
  rw [norm_0]
  decide +kernel

theorem err_0 : 8*(ipair 36 34 A (G ⟨0,by decide⟩) H-(M:ℤ)*β ⟨0,by decide⟩*P ⟨0,by decide⟩)^2≤(err ⟨0,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨0,by decide⟩) := by
  rw [cross_0]
  decide +kernel

theorem norm_1 : ipair 36 34 A (G ⟨1,by decide⟩) (G ⟨1,by decide⟩)=(64465673074633322125763351934491720192098234456426593533853880677584:ℤ) :=
  (product_box (gval ⟨1,by decide⟩) (gval ⟨1,by decide⟩)).trans norm_checked_1

theorem cross_1 : ipair 36 34 A (G ⟨1,by decide⟩) H=(2300549900250949437907011419008064219647152237160003638208:ℤ) :=
  (product_box (gval ⟨1,by decide⟩) hval).trans cross_checked_1

theorem trace_1 : (B:ℤ)*ipair 36 34 A (G ⟨1,by decide⟩) (G ⟨1,by decide⟩)≤(tr ⟨1,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨1,by decide⟩) := by
  rw [norm_1]
  decide +kernel

theorem err_1 : 8*(ipair 36 34 A (G ⟨1,by decide⟩) H-(M:ℤ)*β ⟨1,by decide⟩*P ⟨1,by decide⟩)^2≤(err ⟨1,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨1,by decide⟩) := by
  rw [cross_1]
  decide +kernel

theorem norm_2 : ipair 36 34 A (G ⟨2,by decide⟩) (G ⟨2,by decide⟩)=(91295569717374046257831031237316267909783050738501445779871150721152:ℤ) :=
  (product_box (gval ⟨2,by decide⟩) (gval ⟨2,by decide⟩)).trans norm_checked_2

theorem cross_2 : ipair 36 34 A (G ⟨2,by decide⟩) H=(2728521877376012746571666346053968782095324360228389317440:ℤ) :=
  (product_box (gval ⟨2,by decide⟩) hval).trans cross_checked_2

theorem trace_2 : (B:ℤ)*ipair 36 34 A (G ⟨2,by decide⟩) (G ⟨2,by decide⟩)≤(tr ⟨2,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨2,by decide⟩) := by
  rw [norm_2]
  decide +kernel

theorem err_2 : 8*(ipair 36 34 A (G ⟨2,by decide⟩) H-(M:ℤ)*β ⟨2,by decide⟩*P ⟨2,by decide⟩)^2≤(err ⟨2,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨2,by decide⟩) := by
  rw [cross_2]
  decide +kernel

theorem norm_3 : ipair 36 34 A (G ⟨3,by decide⟩) (G ⟨3,by decide⟩)=(37358679014049957386921999653649106759968714307115717076294666699648:ℤ) :=
  (product_box (gval ⟨3,by decide⟩) (gval ⟨3,by decide⟩)).trans norm_checked_3

theorem cross_3 : ipair 36 34 A (G ⟨3,by decide⟩) H=(1443922793364409571872088043643704215514536298851943821440:ℤ) :=
  (product_box (gval ⟨3,by decide⟩) hval).trans cross_checked_3

theorem trace_3 : (B:ℤ)*ipair 36 34 A (G ⟨3,by decide⟩) (G ⟨3,by decide⟩)≤(tr ⟨3,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨3,by decide⟩) := by
  rw [norm_3]
  decide +kernel

theorem err_3 : 8*(ipair 36 34 A (G ⟨3,by decide⟩) H-(M:ℤ)*β ⟨3,by decide⟩*P ⟨3,by decide⟩)^2≤(err ⟨3,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨3,by decide⟩) := by
  rw [cross_3]
  decide +kernel

theorem residual : ∀ e i,G e i=(M:ℤ)*χ e i-integerOp 36 34 (field e) i.1 i.2 := by
  intro e
  fin_cases e
  · exact residual_0
  · exact residual_1
  · exact residual_2
  · exact residual_3

theorem traces : ∀ e,(B:ℤ)*ipair 36 34 A (G e) (G e)≤(tr e:ℤ)*((M:ℤ)^2*β e) := by
  intro e
  fin_cases e
  · exact trace_0
  · exact trace_1
  · exact trace_2
  · exact trace_3

theorem errors : ∀ e,8*(ipair 36 34 A (G e) H-(M:ℤ)*β e*P e)^2≤(err e:ℤ)*((M:ℤ)^2*β e) := by
  intro e
  fin_cases e
  · exact err_0
  · exact err_1
  · exact err_2
  · exact err_3

theorem rect : (row 0).Rect 36 34 := by
  apply rect_of_contra (row 0) (Free.Stability.Hermite.checked 0 (by decide)) 36 34 weights_positive
  exact Strichartz.Med.Local55.integer_certificate 36 34 mass M B full di A χ₀ H χ G
    rep₀ rep field₀ field β₀ m₀ q₀ β m q tr err P
    hM hB ha hd hb hb₀ hq hq₀ hmass₀ hmass features₀ features split main_residual residual
    traces errors trace cost
end Strichartz.Med.Scalar64.Row0_36_34
#print axioms Strichartz.Med.Scalar64.Row0_36_34.rect

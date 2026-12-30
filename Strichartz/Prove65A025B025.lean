module

public import Strichartz.CoreBridge64
import all Strichartz.CoreBridge64
public import Strichartz.Fast65A025B025
import all Strichartz.Fast65A025B025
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
namespace Strichartz.Med.Scalar64.Row0_25_25
open Finset Free.Stability.Hermite
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33 Strichartz.Med.Local44
open Strichartz.Med.Local55
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable def full (i j : ℕ) : ℕ := delta (Finite30.fastCost (row 0) 25 25 i j)

theorem product_box (v w : ℕ → ℕ → ℤ) :
    ipair 25 25 A (fun i => v i.1 i.2) (fun i => w i.1 i.2) =
      Medium.total 26 (fun i => Medium.total 26 (fun j =>
        (weighted i j:ℤ)*v i j*w i j)) := by
  simpa only [ipair,A] using (sum_box 25 25
    (fun i j => (weighted i j:ℤ)*v i j*w i j))

theorem hM : 0<M := by decide +kernel

theorem hB : 0<B := by decide +kernel

theorem ha : ∀ i,0<A i := by decide +kernel

theorem hd : ∀ i : Y,B*Resolvent32.p 25 25 i≤A i*di i := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel

theorem hb : ∀ e,0<β e := by decide +kernel

theorem hb₀ : 0<β₀ := by decide +kernel

theorem hq : ∀ e,q e*β e≤B*m e := by decide +kernel

theorem hq₀ : q₀*β₀≤B*m₀ := by decide +kernel

theorem hmass₀ : m₀=∑ i : Y,Resolvent32.p 25 25 i*χ₀ i := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel

theorem hmass : ∀ e,m e=∑ i : Y,Resolvent32.p 25 25 i*χ e i := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel

theorem grouped₀ : ∀ i,χ₀ i≠0 → rep₀=i ∨ rep₀=reflection 25 25 i := by decide +kernel

theorem grouped : ∀ e i,χ e i≠0 → rep e=i ∨ rep e=reflection 25 25 i := by decide +kernel

theorem features₀ : ∀ i r,χ₀ i≠0 → f 25 25 i r=f 25 25 rep₀ r := by
  intro i r hi
  rcases grouped₀ i hi with h | h
  · rw [h]
  · rw [h,feature_reflection]

theorem features : ∀ e i r,χ e i≠0 → f 25 25 i r=f 25 25 (rep e) r := by
  intro e i r hi
  rcases grouped e i hi with h | h
  · rw [h]
  · rw [h,feature_reflection]

theorem split : ∀ i : Y,di i+full i.1 i.2=mass+q₀*χ₀ i+∑ e,q e*χ e i := by decide +kernel

theorem weights_positive : tests 25 25 (Finite30.fastCost (row 0) 25 25)=true := Strichartz.Short65.test_pos _ _ (by decide +kernel)

theorem trace : 8*(∑ e,tr e)≤7*B := by decide +kernel

theorem main_residual : ∀ i : Y,H i=(M:ℤ)*χ₀ i+(∑ e,P e*χ e i)-
    integerOp 25 25 field₀ i.1 i.2  := by
  intro i
  have hs : (∑ e : E, P e*χ e i) = (Strichartz.Core64.total 18 (fun e => ps.get e * (if group i=e+1 then 1 else 0))) := by
    simp only [P, χ, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Strichartz.CoreBridge64.sum_fin_total 18 (fun e : Nat => ps.get e * (if group i=e+1 then (1:Int) else 0))
  rw [hs]
  exact core_main_residual i


theorem main_norm : ipair 25 25 A H H=(2112866016421964598657092870161119509925000:ℤ) :=
  (product_box hval hval).trans main_norm_checked

theorem cost : ipair 25 25 A H H+(∑ e,(err e:ℤ))≤(M:ℤ)^2*β₀+∑ e,(β e:ℤ)*P e^2 := by
  rw [main_norm]
  decide +kernel

theorem norm_0 : ipair 25 25 A (G ⟨0,by decide⟩) (G ⟨0,by decide⟩)=(21002459420112437705097423891447153876895683000:ℤ) :=
  (product_box (gval ⟨0,by decide⟩) (gval ⟨0,by decide⟩)).trans norm_checked_0

theorem cross_0 : ipair 25 25 A (G ⟨0,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨0,by decide⟩) hval).trans cross_checked_0

theorem trace_0 : (B:ℤ)*ipair 25 25 A (G ⟨0,by decide⟩) (G ⟨0,by decide⟩)≤(tr ⟨0,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨0,by decide⟩) := by
  rw [norm_0]
  decide +kernel

theorem err_0 : 8*(ipair 25 25 A (G ⟨0,by decide⟩) H-(M:ℤ)*β ⟨0,by decide⟩*P ⟨0,by decide⟩)^2≤(err ⟨0,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨0,by decide⟩) := by
  rw [cross_0]
  decide +kernel

theorem norm_1 : ipair 25 25 A (G ⟨1,by decide⟩) (G ⟨1,by decide⟩)=(21002459420112432722515393906631647790955745500:ℤ) :=
  (product_box (gval ⟨1,by decide⟩) (gval ⟨1,by decide⟩)).trans norm_checked_1

theorem cross_1 : ipair 25 25 A (G ⟨1,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨1,by decide⟩) hval).trans cross_checked_1

theorem trace_1 : (B:ℤ)*ipair 25 25 A (G ⟨1,by decide⟩) (G ⟨1,by decide⟩)≤(tr ⟨1,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨1,by decide⟩) := by
  rw [norm_1]
  decide +kernel

theorem err_1 : 8*(ipair 25 25 A (G ⟨1,by decide⟩) H-(M:ℤ)*β ⟨1,by decide⟩*P ⟨1,by decide⟩)^2≤(err ⟨1,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨1,by decide⟩) := by
  rw [cross_1]
  decide +kernel

theorem norm_2 : ipair 25 25 A (G ⟨2,by decide⟩) (G ⟨2,by decide⟩)=(3481080196443151641775000512082976111272287983348006000:ℤ) :=
  (product_box (gval ⟨2,by decide⟩) (gval ⟨2,by decide⟩)).trans norm_checked_2

theorem cross_2 : ipair 25 25 A (G ⟨2,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨2,by decide⟩) hval).trans cross_checked_2

theorem trace_2 : (B:ℤ)*ipair 25 25 A (G ⟨2,by decide⟩) (G ⟨2,by decide⟩)≤(tr ⟨2,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨2,by decide⟩) := by
  rw [norm_2]
  decide +kernel

theorem err_2 : 8*(ipair 25 25 A (G ⟨2,by decide⟩) H-(M:ℤ)*β ⟨2,by decide⟩*P ⟨2,by decide⟩)^2≤(err ⟨2,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨2,by decide⟩) := by
  rw [cross_2]
  decide +kernel

theorem norm_3 : ipair 25 25 A (G ⟨3,by decide⟩) (G ⟨3,by decide⟩)=(3481080196443151641774938033447740566552469150888182000:ℤ) :=
  (product_box (gval ⟨3,by decide⟩) (gval ⟨3,by decide⟩)).trans norm_checked_3

theorem cross_3 : ipair 25 25 A (G ⟨3,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨3,by decide⟩) hval).trans cross_checked_3

theorem trace_3 : (B:ℤ)*ipair 25 25 A (G ⟨3,by decide⟩) (G ⟨3,by decide⟩)≤(tr ⟨3,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨3,by decide⟩) := by
  rw [norm_3]
  decide +kernel

theorem err_3 : 8*(ipair 25 25 A (G ⟨3,by decide⟩) H-(M:ℤ)*β ⟨3,by decide⟩*P ⟨3,by decide⟩)^2≤(err ⟨3,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨3,by decide⟩) := by
  rw [cross_3]
  decide +kernel

theorem norm_4 : ipair 25 25 A (G ⟨4,by decide⟩) (G ⟨4,by decide⟩)=(7166431050097675012745684991495762654313067176751155600:ℤ) :=
  (product_box (gval ⟨4,by decide⟩) (gval ⟨4,by decide⟩)).trans norm_checked_4

theorem cross_4 : ipair 25 25 A (G ⟨4,by decide⟩) H=(1050738361447129992872844566220008956323019640200:ℤ) :=
  (product_box (gval ⟨4,by decide⟩) hval).trans cross_checked_4

theorem trace_4 : (B:ℤ)*ipair 25 25 A (G ⟨4,by decide⟩) (G ⟨4,by decide⟩)≤(tr ⟨4,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨4,by decide⟩) := by
  rw [norm_4]
  decide +kernel

theorem err_4 : 8*(ipair 25 25 A (G ⟨4,by decide⟩) H-(M:ℤ)*β ⟨4,by decide⟩*P ⟨4,by decide⟩)^2≤(err ⟨4,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨4,by decide⟩) := by
  rw [cross_4]
  decide +kernel

theorem norm_5 : ipair 25 25 A (G ⟨5,by decide⟩) (G ⟨5,by decide⟩)=(16119157334291858945902965029555991982472067918432387000:ℤ) :=
  (product_box (gval ⟨5,by decide⟩) (gval ⟨5,by decide⟩)).trans norm_checked_5

theorem cross_5 : ipair 25 25 A (G ⟨5,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨5,by decide⟩) hval).trans cross_checked_5

theorem trace_5 : (B:ℤ)*ipair 25 25 A (G ⟨5,by decide⟩) (G ⟨5,by decide⟩)≤(tr ⟨5,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨5,by decide⟩) := by
  rw [norm_5]
  decide +kernel

theorem err_5 : 8*(ipair 25 25 A (G ⟨5,by decide⟩) H-(M:ℤ)*β ⟨5,by decide⟩*P ⟨5,by decide⟩)^2≤(err ⟨5,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨5,by decide⟩) := by
  rw [cross_5]
  decide +kernel

theorem norm_6 : ipair 25 25 A (G ⟨6,by decide⟩) (G ⟨6,by decide⟩)=(16119157334291858945902931054600652624293249620369031000:ℤ) :=
  (product_box (gval ⟨6,by decide⟩) (gval ⟨6,by decide⟩)).trans norm_checked_6

theorem cross_6 : ipair 25 25 A (G ⟨6,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨6,by decide⟩) hval).trans cross_checked_6

theorem trace_6 : (B:ℤ)*ipair 25 25 A (G ⟨6,by decide⟩) (G ⟨6,by decide⟩)≤(tr ⟨6,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨6,by decide⟩) := by
  rw [norm_6]
  decide +kernel

theorem err_6 : 8*(ipair 25 25 A (G ⟨6,by decide⟩) H-(M:ℤ)*β ⟨6,by decide⟩*P ⟨6,by decide⟩)^2≤(err ⟨6,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨6,by decide⟩) := by
  rw [cross_6]
  decide +kernel

theorem norm_7 : ipair 25 25 A (G ⟨7,by decide⟩) (G ⟨7,by decide⟩)=(28189905967033217324052860615283683261428984995496043300:ℤ) :=
  (product_box (gval ⟨7,by decide⟩) (gval ⟨7,by decide⟩)).trans norm_checked_7

theorem cross_7 : ipair 25 25 A (G ⟨7,by decide⟩) H=(1982683712401860208030633951622103092904550497700:ℤ) :=
  (product_box (gval ⟨7,by decide⟩) hval).trans cross_checked_7

theorem trace_7 : (B:ℤ)*ipair 25 25 A (G ⟨7,by decide⟩) (G ⟨7,by decide⟩)≤(tr ⟨7,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨7,by decide⟩) := by
  rw [norm_7]
  decide +kernel

theorem err_7 : 8*(ipair 25 25 A (G ⟨7,by decide⟩) H-(M:ℤ)*β ⟨7,by decide⟩*P ⟨7,by decide⟩)^2≤(err ⟨7,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨7,by decide⟩) := by
  rw [cross_7]
  decide +kernel

theorem norm_8 : ipair 25 25 A (G ⟨8,by decide⟩) (G ⟨8,by decide⟩)=(51955672356101277454657043932112762555472014664471034000:ℤ) :=
  (product_box (gval ⟨8,by decide⟩) (gval ⟨8,by decide⟩)).trans norm_checked_8

theorem cross_8 : ipair 25 25 A (G ⟨8,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨8,by decide⟩) hval).trans cross_checked_8

theorem trace_8 : (B:ℤ)*ipair 25 25 A (G ⟨8,by decide⟩) (G ⟨8,by decide⟩)≤(tr ⟨8,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨8,by decide⟩) := by
  rw [norm_8]
  decide +kernel

theorem err_8 : 8*(ipair 25 25 A (G ⟨8,by decide⟩) H-(M:ℤ)*β ⟨8,by decide⟩*P ⟨8,by decide⟩)^2≤(err ⟨8,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨8,by decide⟩) := by
  rw [cross_8]
  decide +kernel

theorem norm_9 : ipair 25 25 A (G ⟨9,by decide⟩) (G ⟨9,by decide⟩)=(51955672356101277454656368069410028718530668352225548000:ℤ) :=
  (product_box (gval ⟨9,by decide⟩) (gval ⟨9,by decide⟩)).trans norm_checked_9

theorem cross_9 : ipair 25 25 A (G ⟨9,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨9,by decide⟩) hval).trans cross_checked_9

theorem trace_9 : (B:ℤ)*ipair 25 25 A (G ⟨9,by decide⟩) (G ⟨9,by decide⟩)≤(tr ⟨9,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨9,by decide⟩) := by
  rw [norm_9]
  decide +kernel

theorem err_9 : 8*(ipair 25 25 A (G ⟨9,by decide⟩) H-(M:ℤ)*β ⟨9,by decide⟩*P ⟨9,by decide⟩)^2≤(err ⟨9,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨9,by decide⟩) := by
  rw [cross_9]
  decide +kernel

theorem norm_10 : ipair 25 25 A (G ⟨10,by decide⟩) (G ⟨10,by decide⟩)=(77660194628275691022229790469397600210940061541556583600:ℤ) :=
  (product_box (gval ⟨10,by decide⟩) (gval ⟨10,by decide⟩)).trans norm_checked_10

theorem cross_10 : ipair 25 25 A (G ⟨10,by decide⟩) H=(3172446189369557990288775538828773238228949761000:ℤ) :=
  (product_box (gval ⟨10,by decide⟩) hval).trans cross_checked_10

theorem trace_10 : (B:ℤ)*ipair 25 25 A (G ⟨10,by decide⟩) (G ⟨10,by decide⟩)≤(tr ⟨10,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨10,by decide⟩) := by
  rw [norm_10]
  decide +kernel

theorem err_10 : 8*(ipair 25 25 A (G ⟨10,by decide⟩) H-(M:ℤ)*β ⟨10,by decide⟩*P ⟨10,by decide⟩)^2≤(err ⟨10,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨10,by decide⟩) := by
  rw [cross_10]
  decide +kernel

theorem norm_11 : ipair 25 25 A (G ⟨11,by decide⟩) (G ⟨11,by decide⟩)=(118156115053290017862187403755825675528953660861505183500:ℤ) :=
  (product_box (gval ⟨11,by decide⟩) (gval ⟨11,by decide⟩)).trans norm_checked_11

theorem cross_11 : ipair 25 25 A (G ⟨11,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨11,by decide⟩) hval).trans cross_checked_11

theorem trace_11 : (B:ℤ)*ipair 25 25 A (G ⟨11,by decide⟩) (G ⟨11,by decide⟩)≤(tr ⟨11,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨11,by decide⟩) := by
  rw [norm_11]
  decide +kernel

theorem err_11 : 8*(ipair 25 25 A (G ⟨11,by decide⟩) H-(M:ℤ)*β ⟨11,by decide⟩*P ⟨11,by decide⟩)^2≤(err ⟨11,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨11,by decide⟩) := by
  rw [cross_11]
  decide +kernel

theorem norm_12 : ipair 25 25 A (G ⟨12,by decide⟩) (G ⟨12,by decide⟩)=(118156115053290017862187144444694416367894444187905430500:ℤ) :=
  (product_box (gval ⟨12,by decide⟩) (gval ⟨12,by decide⟩)).trans norm_checked_12

theorem cross_12 : ipair 25 25 A (G ⟨12,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨12,by decide⟩) hval).trans cross_checked_12

theorem trace_12 : (B:ℤ)*ipair 25 25 A (G ⟨12,by decide⟩) (G ⟨12,by decide⟩)≤(tr ⟨12,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨12,by decide⟩) := by
  rw [norm_12]
  decide +kernel

theorem err_12 : 8*(ipair 25 25 A (G ⟨12,by decide⟩) H-(M:ℤ)*β ⟨12,by decide⟩*P ⟨12,by decide⟩)^2≤(err ⟨12,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨12,by decide⟩) := by
  rw [cross_12]
  decide +kernel

theorem norm_13 : ipair 25 25 A (G ⟨13,by decide⟩) (G ⟨13,by decide⟩)=(150896696015161430314064682161852625223648131257955536900:ℤ) :=
  (product_box (gval ⟨13,by decide⟩) (gval ⟨13,by decide⟩)).trans norm_checked_13

theorem cross_13 : ipair 25 25 A (G ⟨13,by decide⟩) H=(4327890758756921507998913044156372131267346790500:ℤ) :=
  (product_box (gval ⟨13,by decide⟩) hval).trans cross_checked_13

theorem trace_13 : (B:ℤ)*ipair 25 25 A (G ⟨13,by decide⟩) (G ⟨13,by decide⟩)≤(tr ⟨13,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨13,by decide⟩) := by
  rw [norm_13]
  decide +kernel

theorem err_13 : 8*(ipair 25 25 A (G ⟨13,by decide⟩) H-(M:ℤ)*β ⟨13,by decide⟩*P ⟨13,by decide⟩)^2≤(err ⟨13,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨13,by decide⟩) := by
  rw [cross_13]
  decide +kernel

theorem norm_14 : ipair 25 25 A (G ⟨14,by decide⟩) (G ⟨14,by decide⟩)=(191160386084565688952049920214585201885949176199046801500:ℤ) :=
  (product_box (gval ⟨14,by decide⟩) (gval ⟨14,by decide⟩)).trans norm_checked_14

theorem cross_14 : ipair 25 25 A (G ⟨14,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨14,by decide⟩) hval).trans cross_checked_14

theorem trace_14 : (B:ℤ)*ipair 25 25 A (G ⟨14,by decide⟩) (G ⟨14,by decide⟩)≤(tr ⟨14,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨14,by decide⟩) := by
  rw [norm_14]
  decide +kernel

theorem err_14 : 8*(ipair 25 25 A (G ⟨14,by decide⟩) H-(M:ℤ)*β ⟨14,by decide⟩*P ⟨14,by decide⟩)^2≤(err ⟨14,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨14,by decide⟩) := by
  rw [cross_14]
  decide +kernel

theorem norm_15 : ipair 25 25 A (G ⟨15,by decide⟩) (G ⟨15,by decide⟩)=(191160386084565688952048328053049734416992708864290560000:ℤ) :=
  (product_box (gval ⟨15,by decide⟩) (gval ⟨15,by decide⟩)).trans norm_checked_15

theorem cross_15 : ipair 25 25 A (G ⟨15,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨15,by decide⟩) hval).trans cross_checked_15

theorem trace_15 : (B:ℤ)*ipair 25 25 A (G ⟨15,by decide⟩) (G ⟨15,by decide⟩)≤(tr ⟨15,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨15,by decide⟩) := by
  rw [norm_15]
  decide +kernel

theorem err_15 : 8*(ipair 25 25 A (G ⟨15,by decide⟩) H-(M:ℤ)*β ⟨15,by decide⟩*P ⟨15,by decide⟩)^2≤(err ⟨15,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨15,by decide⟩) := by
  rw [cross_15]
  decide +kernel

theorem norm_16 : ipair 25 25 A (G ⟨16,by decide⟩) (G ⟨16,by decide⟩)=(207873165123823582463478647928965199110485650430280776100:ℤ) :=
  (product_box (gval ⟨16,by decide⟩) (gval ⟨16,by decide⟩)).trans norm_checked_16

theorem cross_16 : ipair 25 25 A (G ⟨16,by decide⟩) H=(5050886937572863425230812826273511887815103170300:ℤ) :=
  (product_box (gval ⟨16,by decide⟩) hval).trans cross_checked_16

theorem trace_16 : (B:ℤ)*ipair 25 25 A (G ⟨16,by decide⟩) (G ⟨16,by decide⟩)≤(tr ⟨16,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨16,by decide⟩) := by
  rw [norm_16]
  decide +kernel

theorem err_16 : 8*(ipair 25 25 A (G ⟨16,by decide⟩) H-(M:ℤ)*β ⟨16,by decide⟩*P ⟨16,by decide⟩)^2≤(err ⟨16,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨16,by decide⟩) := by
  rw [cross_16]
  decide +kernel

theorem norm_17 : ipair 25 25 A (G ⟨17,by decide⟩) (G ⟨17,by decide⟩)=(298201096196835246441204593358630728226721048114047723000:ℤ) :=
  (product_box (gval ⟨17,by decide⟩) (gval ⟨17,by decide⟩)).trans norm_checked_17

theorem cross_17 : ipair 25 25 A (G ⟨17,by decide⟩) H=(0:ℤ) :=
  (product_box (gval ⟨17,by decide⟩) hval).trans cross_checked_17

theorem trace_17 : (B:ℤ)*ipair 25 25 A (G ⟨17,by decide⟩) (G ⟨17,by decide⟩)≤(tr ⟨17,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨17,by decide⟩) := by
  rw [norm_17]
  decide +kernel

theorem err_17 : 8*(ipair 25 25 A (G ⟨17,by decide⟩) H-(M:ℤ)*β ⟨17,by decide⟩*P ⟨17,by decide⟩)^2≤(err ⟨17,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨17,by decide⟩) := by
  rw [cross_17]
  decide +kernel

theorem residual : ∀ e i,G e i=(M:ℤ)*χ e i-integerOp 25 25 (field e) i.1 i.2 := by
  intro e
  fin_cases e
  · exact residual_0
  · exact residual_1
  · exact residual_2
  · exact residual_3
  · exact residual_4
  · exact residual_5
  · exact residual_6
  · exact residual_7
  · exact residual_8
  · exact residual_9
  · exact residual_10
  · exact residual_11
  · exact residual_12
  · exact residual_13
  · exact residual_14
  · exact residual_15
  · exact residual_16
  · exact residual_17

theorem traces : ∀ e,(B:ℤ)*ipair 25 25 A (G e) (G e)≤(tr e:ℤ)*((M:ℤ)^2*β e) := by
  intro e
  fin_cases e
  · exact trace_0
  · exact trace_1
  · exact trace_2
  · exact trace_3
  · exact trace_4
  · exact trace_5
  · exact trace_6
  · exact trace_7
  · exact trace_8
  · exact trace_9
  · exact trace_10
  · exact trace_11
  · exact trace_12
  · exact trace_13
  · exact trace_14
  · exact trace_15
  · exact trace_16
  · exact trace_17

theorem errors : ∀ e,8*(ipair 25 25 A (G e) H-(M:ℤ)*β e*P e)^2≤(err e:ℤ)*((M:ℤ)^2*β e) := by
  intro e
  fin_cases e
  · exact err_0
  · exact err_1
  · exact err_2
  · exact err_3
  · exact err_4
  · exact err_5
  · exact err_6
  · exact err_7
  · exact err_8
  · exact err_9
  · exact err_10
  · exact err_11
  · exact err_12
  · exact err_13
  · exact err_14
  · exact err_15
  · exact err_16
  · exact err_17

theorem rect : (row 0).Rect 25 25 := by
  apply rect_of_contra (row 0) (Free.Stability.Hermite.checked 0 (by decide)) 25 25 weights_positive
  exact Strichartz.Med.Local55.integer_certificate 25 25 mass M B full di A χ₀ H χ G
    rep₀ rep field₀ field β₀ m₀ q₀ β m q tr err P
    hM hB ha hd hb hb₀ hq hq₀ hmass₀ hmass features₀ features split main_residual residual
    traces errors trace cost
end Strichartz.Med.Scalar64.Row0_25_25
#print axioms Strichartz.Med.Scalar64.Row0_25_25.rect

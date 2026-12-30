module

public import Strichartz.CoreBridge64
import all Strichartz.CoreBridge64
public import Strichartz.Fast65A032B032
import all Strichartz.Fast65A032B032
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
namespace Strichartz.Med.Scalar64.Row0_32_32
open Finset Free.Stability.Hermite
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33 Strichartz.Med.Local44
open Strichartz.Med.Local55
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable def full (i j : ℕ) : ℕ := delta (Finite30.fastCost (row 0) 32 32 i j)

theorem product_box (v w : ℕ → ℕ → ℤ) :
    ipair 32 32 A (fun i => v i.1 i.2) (fun i => w i.1 i.2) =
      Medium.total 33 (fun i => Medium.total 33 (fun j =>
        (weighted i j:ℤ)*v i j*w i j)) := by
  simpa only [ipair,A] using (sum_box 32 32
    (fun i j => (weighted i j:ℤ)*v i j*w i j))

theorem hM : 0<M := by decide +kernel

theorem hB : 0<B := by decide +kernel

theorem ha : ∀ i,0<A i := by decide +kernel

theorem hd : ∀ i : Y,B*Resolvent32.p 32 32 i≤A i*di i := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel

theorem hb : ∀ e,0<β e := by decide +kernel

theorem hb₀ : 0<β₀ := by decide +kernel

theorem hq : ∀ e,q e*β e≤B*m e := by decide +kernel

theorem hq₀ : q₀*β₀≤B*m₀ := by decide +kernel

theorem hmass₀ : m₀=∑ i : Y,Resolvent32.p 32 32 i*χ₀ i := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel

theorem hmass : ∀ e,m e=∑ i : Y,Resolvent32.p 32 32 i*χ e i := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel

theorem grouped₀ : ∀ i,χ₀ i≠0 → rep₀=i ∨ rep₀=reflection 32 32 i := by decide +kernel

theorem grouped : ∀ e i,χ e i≠0 → rep e=i ∨ rep e=reflection 32 32 i := by decide +kernel

theorem features₀ : ∀ i r,χ₀ i≠0 → f 32 32 i r=f 32 32 rep₀ r := by
  intro i r hi
  rcases grouped₀ i hi with h | h
  · rw [h]
  · rw [h,feature_reflection]

theorem features : ∀ e i r,χ e i≠0 → f 32 32 i r=f 32 32 (rep e) r := by
  intro e i r hi
  rcases grouped e i hi with h | h
  · rw [h]
  · rw [h,feature_reflection]

theorem split : ∀ i : Y,di i+full i.1 i.2=mass+q₀*χ₀ i+∑ e,q e*χ e i := by decide +kernel

theorem weights_positive : tests 32 32 (Finite30.fastCost (row 0) 32 32)=true := Strichartz.Short65.test_pos _ _ (by decide +kernel)

theorem trace : 8*(∑ e,tr e)≤7*B := by decide +kernel

theorem main_residual : ∀ i : Y,H i=(M:ℤ)*χ₀ i+(∑ e,P e*χ e i)-
    integerOp 32 32 field₀ i.1 i.2  := by
  intro i
  have hs : (∑ e : E, P e*χ e i) = (Strichartz.Core64.total 23 (fun e => ps.get e * (if group i=e+1 then 1 else 0))) := by
    simp only [P, χ, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Strichartz.CoreBridge64.sum_fin_total 23 (fun e : Nat => ps.get e * (if group i=e+1 then (1:Int) else 0))
  rw [hs]
  exact core_main_residual i


theorem main_norm : ipair 32 32 A H H=(33113153477827124284483093967668388268788377088:ℤ) :=
  (product_box hval hval).trans main_norm_checked

theorem cost : ipair 32 32 A H H+(∑ e,(err e:ℤ))≤(M:ℤ)^2*β₀+∑ e,(β e:ℤ)*P e^2 := by
  rw [main_norm]
  decide +kernel

theorem norm_0 : ipair 32 32 A (G ⟨0,by decide⟩) (G ⟨0,by decide⟩)=(685591994305800811425417442013106905593524225437824:ℤ) :=
  (product_box (gval ⟨0,by decide⟩) (gval ⟨0,by decide⟩)).trans norm_checked_0

theorem cross_0 : ipair 32 32 A (G ⟨0,by decide⟩) H=(16307163520000000000000:ℤ) :=
  (product_box (gval ⟨0,by decide⟩) hval).trans cross_checked_0

theorem trace_0 : (B:ℤ)*ipair 32 32 A (G ⟨0,by decide⟩) (G ⟨0,by decide⟩)≤(tr ⟨0,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨0,by decide⟩) := by
  rw [norm_0]
  decide +kernel

theorem err_0 : 8*(ipair 32 32 A (G ⟨0,by decide⟩) H-(M:ℤ)*β ⟨0,by decide⟩*P ⟨0,by decide⟩)^2≤(err ⟨0,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨0,by decide⟩) := by
  rw [cross_0]
  decide +kernel

theorem norm_1 : ipair 32 32 A (G ⟨1,by decide⟩) (G ⟨1,by decide⟩)=(685591994305800947790141863882316550061498810002624:ℤ) :=
  (product_box (gval ⟨1,by decide⟩) (gval ⟨1,by decide⟩)).trans norm_checked_1

theorem cross_1 : ipair 32 32 A (G ⟨1,by decide⟩) H=(-16302807040000000000000:ℤ) :=
  (product_box (gval ⟨1,by decide⟩) hval).trans cross_checked_1

theorem trace_1 : (B:ℤ)*ipair 32 32 A (G ⟨1,by decide⟩) (G ⟨1,by decide⟩)≤(tr ⟨1,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨1,by decide⟩) := by
  rw [norm_1]
  decide +kernel

theorem err_1 : 8*(ipair 32 32 A (G ⟨1,by decide⟩) H-(M:ℤ)*β ⟨1,by decide⟩*P ⟨1,by decide⟩)^2≤(err ⟨1,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨1,by decide⟩) := by
  rw [cross_1]
  decide +kernel

theorem norm_2 : ipair 32 32 A (G ⟨2,by decide⟩) (G ⟨2,by decide⟩)=(9563569236573977912906386713857252949406034936438641546116352:ℤ) :=
  (product_box (gval ⟨2,by decide⟩) (gval ⟨2,by decide⟩)).trans norm_checked_2

theorem cross_2 : ipair 32 32 A (G ⟨2,by decide⟩) H=(177651328625317257474090748978773777468657406554655232:ℤ) :=
  (product_box (gval ⟨2,by decide⟩) hval).trans cross_checked_2

theorem trace_2 : (B:ℤ)*ipair 32 32 A (G ⟨2,by decide⟩) (G ⟨2,by decide⟩)≤(tr ⟨2,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨2,by decide⟩) := by
  rw [norm_2]
  decide +kernel

theorem err_2 : 8*(ipair 32 32 A (G ⟨2,by decide⟩) H-(M:ℤ)*β ⟨2,by decide⟩*P ⟨2,by decide⟩)^2≤(err ⟨2,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨2,by decide⟩) := by
  rw [cross_2]
  decide +kernel

theorem norm_3 : ipair 32 32 A (G ⟨3,by decide⟩) (G ⟨3,by decide⟩)=(74493834143367148739652086011107856355473179038520822879055104:ℤ) :=
  (product_box (gval ⟨3,by decide⟩) (gval ⟨3,by decide⟩)).trans norm_checked_3

theorem cross_3 : ipair 32 32 A (G ⟨3,by decide⟩) H=(475143017938812611219170383270930394705139477199258624:ℤ) :=
  (product_box (gval ⟨3,by decide⟩) hval).trans cross_checked_3

theorem trace_3 : (B:ℤ)*ipair 32 32 A (G ⟨3,by decide⟩) (G ⟨3,by decide⟩)≤(tr ⟨3,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨3,by decide⟩) := by
  rw [norm_3]
  decide +kernel

theorem err_3 : 8*(ipair 32 32 A (G ⟨3,by decide⟩) H-(M:ℤ)*β ⟨3,by decide⟩*P ⟨3,by decide⟩)^2≤(err ⟨3,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨3,by decide⟩) := by
  rw [cross_3]
  decide +kernel

theorem norm_4 : ipair 32 32 A (G ⟨4,by decide⟩) (G ⟨4,by decide⟩)=(429167871346119316993451661522857846825051056650816105208504064:ℤ) :=
  (product_box (gval ⟨4,by decide⟩) (gval ⟨4,by decide⟩)).trans norm_checked_4

theorem cross_4 : ipair 32 32 A (G ⟨4,by decide⟩) H=(1096816089096634614843601318502146590982479619865711104:ℤ) :=
  (product_box (gval ⟨4,by decide⟩) hval).trans cross_checked_4

theorem trace_4 : (B:ℤ)*ipair 32 32 A (G ⟨4,by decide⟩) (G ⟨4,by decide⟩)≤(tr ⟨4,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨4,by decide⟩) := by
  rw [norm_4]
  decide +kernel

theorem err_4 : 8*(ipair 32 32 A (G ⟨4,by decide⟩) H-(M:ℤ)*β ⟨4,by decide⟩*P ⟨4,by decide⟩)^2≤(err ⟨4,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨4,by decide⟩) := by
  rw [cross_4]
  decide +kernel

theorem norm_5 : ipair 32 32 A (G ⟨5,by decide⟩) (G ⟨5,by decide⟩)=(1076949521495899389252652927947086795407015167467267794234563840:ℤ) :=
  (product_box (gval ⟨5,by decide⟩) (gval ⟨5,by decide⟩)).trans norm_checked_5

theorem cross_5 : ipair 32 32 A (G ⟨5,by decide⟩) H=(2040423535083520000000000000:ℤ) :=
  (product_box (gval ⟨5,by decide⟩) hval).trans cross_checked_5

theorem trace_5 : (B:ℤ)*ipair 32 32 A (G ⟨5,by decide⟩) (G ⟨5,by decide⟩)≤(tr ⟨5,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨5,by decide⟩) := by
  rw [norm_5]
  decide +kernel

theorem err_5 : 8*(ipair 32 32 A (G ⟨5,by decide⟩) H-(M:ℤ)*β ⟨5,by decide⟩*P ⟨5,by decide⟩)^2≤(err ⟨5,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨5,by decide⟩) := by
  rw [cross_5]
  decide +kernel

theorem norm_6 : ipair 32 32 A (G ⟨6,by decide⟩) (G ⟨6,by decide⟩)=(1076949521495899389252757492058570806707571628533532622444440832:ℤ) :=
  (product_box (gval ⟨6,by decide⟩) (gval ⟨6,by decide⟩)).trans norm_checked_6

theorem cross_6 : ipair 32 32 A (G ⟨6,by decide⟩) H=(-2044717965508608000000000000:ℤ) :=
  (product_box (gval ⟨6,by decide⟩) hval).trans cross_checked_6

theorem trace_6 : (B:ℤ)*ipair 32 32 A (G ⟨6,by decide⟩) (G ⟨6,by decide⟩)≤(tr ⟨6,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨6,by decide⟩) := by
  rw [norm_6]
  decide +kernel

theorem err_6 : 8*(ipair 32 32 A (G ⟨6,by decide⟩) H-(M:ℤ)*β ⟨6,by decide⟩*P ⟨6,by decide⟩)^2≤(err ⟨6,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨6,by decide⟩) := by
  rw [cross_6]
  decide +kernel

theorem norm_7 : ipair 32 32 A (G ⟨7,by decide⟩) (G ⟨7,by decide⟩)=(1854671483652823597115945794680785239232995256312579751298357504:ℤ) :=
  (product_box (gval ⟨7,by decide⟩) (gval ⟨7,by decide⟩)).trans norm_checked_7

theorem cross_7 : ipair 32 32 A (G ⟨7,by decide⟩) H=(2201956150367658899398832144538220966104482402171697152:ℤ) :=
  (product_box (gval ⟨7,by decide⟩) hval).trans cross_checked_7

theorem trace_7 : (B:ℤ)*ipair 32 32 A (G ⟨7,by decide⟩) (G ⟨7,by decide⟩)≤(tr ⟨7,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨7,by decide⟩) := by
  rw [norm_7]
  decide +kernel

theorem err_7 : 8*(ipair 32 32 A (G ⟨7,by decide⟩) H-(M:ℤ)*β ⟨7,by decide⟩*P ⟨7,by decide⟩)^2≤(err ⟨7,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨7,by decide⟩) := by
  rw [cross_7]
  decide +kernel

theorem norm_8 : ipair 32 32 A (G ⟨8,by decide⟩) (G ⟨8,by decide⟩)=(4005619182732014446292775193345039159414005416190047017033962880:ℤ) :=
  (product_box (gval ⟨8,by decide⟩) (gval ⟨8,by decide⟩)).trans norm_checked_8

theorem cross_8 : ipair 32 32 A (G ⟨8,by decide⟩) H=(3117740650921984000000000000:ℤ) :=
  (product_box (gval ⟨8,by decide⟩) hval).trans cross_checked_8

theorem trace_8 : (B:ℤ)*ipair 32 32 A (G ⟨8,by decide⟩) (G ⟨8,by decide⟩)≤(tr ⟨8,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨8,by decide⟩) := by
  rw [norm_8]
  decide +kernel

theorem err_8 : 8*(ipair 32 32 A (G ⟨8,by decide⟩) H-(M:ℤ)*β ⟨8,by decide⟩*P ⟨8,by decide⟩)^2≤(err ⟨8,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨8,by decide⟩) := by
  rw [cross_8]
  decide +kernel

theorem norm_9 : ipair 32 32 A (G ⟨9,by decide⟩) (G ⟨9,by decide⟩)=(4005619182732014446294037874393517943518958151807835495043543936:ℤ) :=
  (product_box (gval ⟨9,by decide⟩) (gval ⟨9,by decide⟩)).trans norm_checked_9

theorem cross_9 : ipair 32 32 A (G ⟨9,by decide⟩) H=(-3135329347305472000000000000:ℤ) :=
  (product_box (gval ⟨9,by decide⟩) hval).trans cross_checked_9

theorem trace_9 : (B:ℤ)*ipair 32 32 A (G ⟨9,by decide⟩) (G ⟨9,by decide⟩)≤(tr ⟨9,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨9,by decide⟩) := by
  rw [norm_9]
  decide +kernel

theorem err_9 : 8*(ipair 32 32 A (G ⟨9,by decide⟩) H-(M:ℤ)*β ⟨9,by decide⟩*P ⟨9,by decide⟩)^2≤(err ⟨9,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨9,by decide⟩) := by
  rw [cross_9]
  decide +kernel

theorem norm_10 : ipair 32 32 A (G ⟨10,by decide⟩) (G ⟨10,by decide⟩)=(6065136203743005980326546331256220731362467853374121041708382720:ℤ) :=
  (product_box (gval ⟨10,by decide⟩) (gval ⟨10,by decide⟩)).trans norm_checked_10

theorem cross_10 : ipair 32 32 A (G ⟨10,by decide⟩) H=(3867124070191901763733843185452876922562754280232866304:ℤ) :=
  (product_box (gval ⟨10,by decide⟩) hval).trans cross_checked_10

theorem trace_10 : (B:ℤ)*ipair 32 32 A (G ⟨10,by decide⟩) (G ⟨10,by decide⟩)≤(tr ⟨10,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨10,by decide⟩) := by
  rw [norm_10]
  decide +kernel

theorem err_10 : 8*(ipair 32 32 A (G ⟨10,by decide⟩) H-(M:ℤ)*β ⟨10,by decide⟩*P ⟨10,by decide⟩)^2≤(err ⟨10,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨10,by decide⟩) := by
  rw [cross_10]
  decide +kernel

theorem norm_11 : ipair 32 32 A (G ⟨11,by decide⟩) (G ⟨11,by decide⟩)=(11308060126578038386839732139358382778944380768572840309092043136:ℤ) :=
  (product_box (gval ⟨11,by decide⟩) (gval ⟨11,by decide⟩)).trans norm_checked_11

theorem cross_11 : ipair 32 32 A (G ⟨11,by decide⟩) H=(3985194390388736000000000000:ℤ) :=
  (product_box (gval ⟨11,by decide⟩) hval).trans cross_checked_11

theorem trace_11 : (B:ℤ)*ipair 32 32 A (G ⟨11,by decide⟩) (G ⟨11,by decide⟩)≤(tr ⟨11,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨11,by decide⟩) := by
  rw [norm_11]
  decide +kernel

theorem err_11 : 8*(ipair 32 32 A (G ⟨11,by decide⟩) H-(M:ℤ)*β ⟨11,by decide⟩*P ⟨11,by decide⟩)^2≤(err ⟨11,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨11,by decide⟩) := by
  rw [cross_11]
  decide +kernel

theorem norm_12 : ipair 32 32 A (G ⟨12,by decide⟩) (G ⟨12,by decide⟩)=(11308060126578038386840977208438885772257429960056608770302923136:ℤ) :=
  (product_box (gval ⟨12,by decide⟩) (gval ⟨12,by decide⟩)).trans norm_checked_12

theorem cross_12 : ipair 32 32 A (G ⟨12,by decide⟩) H=(-4015978568482816000000000000:ℤ) :=
  (product_box (gval ⟨12,by decide⟩) hval).trans cross_checked_12

theorem trace_12 : (B:ℤ)*ipair 32 32 A (G ⟨12,by decide⟩) (G ⟨12,by decide⟩)≤(tr ⟨12,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨12,by decide⟩) := by
  rw [norm_12]
  decide +kernel

theorem err_12 : 8*(ipair 32 32 A (G ⟨12,by decide⟩) H-(M:ℤ)*β ⟨12,by decide⟩*P ⟨12,by decide⟩)^2≤(err ⟨12,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨12,by decide⟩) := by
  rw [cross_12]
  decide +kernel

theorem norm_13 : ipair 32 32 A (G ⟨13,by decide⟩) (G ⟨13,by decide⟩)=(15100784953085304017036370151205402190148684318166298298474177792:ℤ) :=
  (product_box (gval ⟨13,by decide⟩) (gval ⟨13,by decide⟩)).trans norm_checked_13

theorem cross_13 : ipair 32 32 A (G ⟨13,by decide⟩) H=(5967238497783757455880597901250170486909926266871171072:ℤ) :=
  (product_box (gval ⟨13,by decide⟩) hval).trans cross_checked_13

theorem trace_13 : (B:ℤ)*ipair 32 32 A (G ⟨13,by decide⟩) (G ⟨13,by decide⟩)≤(tr ⟨13,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨13,by decide⟩) := by
  rw [norm_13]
  decide +kernel

theorem err_13 : 8*(ipair 32 32 A (G ⟨13,by decide⟩) H-(M:ℤ)*β ⟨13,by decide⟩*P ⟨13,by decide⟩)^2≤(err ⟨13,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨13,by decide⟩) := by
  rw [cross_13]
  decide +kernel

theorem norm_14 : ipair 32 32 A (G ⟨14,by decide⟩) (G ⟨14,by decide⟩)=(24400089948851086174178498495110166728462664173211651952787421568:ℤ) :=
  (product_box (gval ⟨14,by decide⟩) (gval ⟨14,by decide⟩)).trans norm_checked_14

theorem cross_14 : ipair 32 32 A (G ⟨14,by decide⟩) H=(4160051635814400000000000000:ℤ) :=
  (product_box (gval ⟨14,by decide⟩) hval).trans cross_checked_14

theorem trace_14 : (B:ℤ)*ipair 32 32 A (G ⟨14,by decide⟩) (G ⟨14,by decide⟩)≤(tr ⟨14,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨14,by decide⟩) := by
  rw [norm_14]
  decide +kernel

theorem err_14 : 8*(ipair 32 32 A (G ⟨14,by decide⟩) H-(M:ℤ)*β ⟨14,by decide⟩*P ⟨14,by decide⟩)^2≤(err ⟨14,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨14,by decide⟩) := by
  rw [cross_14]
  decide +kernel

theorem norm_15 : ipair 32 32 A (G ⟨15,by decide⟩) (G ⟨15,by decide⟩)=(24400089948851086174178414908373248047137050211282996491459453824:ℤ) :=
  (product_box (gval ⟨15,by decide⟩) (gval ⟨15,by decide⟩)).trans norm_checked_15

theorem cross_15 : ipair 32 32 A (G ⟨15,by decide⟩) H=(-4210249602957312000000000000:ℤ) :=
  (product_box (gval ⟨15,by decide⟩) hval).trans cross_checked_15

theorem trace_15 : (B:ℤ)*ipair 32 32 A (G ⟨15,by decide⟩) (G ⟨15,by decide⟩)≤(tr ⟨15,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨15,by decide⟩) := by
  rw [norm_15]
  decide +kernel

theorem err_15 : 8*(ipair 32 32 A (G ⟨15,by decide⟩) H-(M:ℤ)*β ⟨15,by decide⟩*P ⟨15,by decide⟩)^2≤(err ⟨15,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨15,by decide⟩) := by
  rw [cross_15]
  decide +kernel

theorem norm_16 : ipair 32 32 A (G ⟨16,by decide⟩) (G ⟨16,by decide⟩)=(28748868727605023945121867415275857828928360362111939180725024768:ℤ) :=
  (product_box (gval ⟨16,by decide⟩) (gval ⟨16,by decide⟩)).trans norm_checked_16

theorem cross_16 : ipair 32 32 A (G ⟨16,by decide⟩) H=(8116495445497597701458295944065863107871044291978136576:ℤ) :=
  (product_box (gval ⟨16,by decide⟩) hval).trans cross_checked_16

theorem trace_16 : (B:ℤ)*ipair 32 32 A (G ⟨16,by decide⟩) (G ⟨16,by decide⟩)≤(tr ⟨16,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨16,by decide⟩) := by
  rw [norm_16]
  decide +kernel

theorem err_16 : 8*(ipair 32 32 A (G ⟨16,by decide⟩) H-(M:ℤ)*β ⟨16,by decide⟩*P ⟨16,by decide⟩)^2≤(err ⟨16,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨16,by decide⟩) := by
  rw [cross_16]
  decide +kernel

theorem norm_17 : ipair 32 32 A (G ⟨17,by decide⟩) (G ⟨17,by decide⟩)=(40452403648619585569490190145618740111209316199089077612715118336:ℤ) :=
  (product_box (gval ⟨17,by decide⟩) (gval ⟨17,by decide⟩)).trans norm_checked_17

theorem cross_17 : ipair 32 32 A (G ⟨17,by decide⟩) H=(3197199424946176000000000000:ℤ) :=
  (product_box (gval ⟨17,by decide⟩) hval).trans cross_checked_17

theorem trace_17 : (B:ℤ)*ipair 32 32 A (G ⟨17,by decide⟩) (G ⟨17,by decide⟩)≤(tr ⟨17,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨17,by decide⟩) := by
  rw [norm_17]
  decide +kernel

theorem err_17 : 8*(ipair 32 32 A (G ⟨17,by decide⟩) H-(M:ℤ)*β ⟨17,by decide⟩*P ⟨17,by decide⟩)^2≤(err ⟨17,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨17,by decide⟩) := by
  rw [cross_17]
  decide +kernel

theorem norm_18 : ipair 32 32 A (G ⟨18,by decide⟩) (G ⟨18,by decide⟩)=(40452403648619585569489975267073340461913491611145810587624807680:ℤ) :=
  (product_box (gval ⟨18,by decide⟩) (gval ⟨18,by decide⟩)).trans norm_checked_18

theorem cross_18 : ipair 32 32 A (G ⟨18,by decide⟩) H=(-3248667091795968000000000000:ℤ) :=
  (product_box (gval ⟨18,by decide⟩) hval).trans cross_checked_18

theorem trace_18 : (B:ℤ)*ipair 32 32 A (G ⟨18,by decide⟩) (G ⟨18,by decide⟩)≤(tr ⟨18,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨18,by decide⟩) := by
  rw [norm_18]
  decide +kernel

theorem err_18 : 8*(ipair 32 32 A (G ⟨18,by decide⟩) H-(M:ℤ)*β ⟨18,by decide⟩*P ⟨18,by decide⟩)^2≤(err ⟨18,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨18,by decide⟩) := by
  rw [cross_18]
  decide +kernel

theorem norm_19 : ipair 32 32 A (G ⟨19,by decide⟩) (G ⟨19,by decide⟩)=(42019050830413739678411012542924551694048605762211310120982547968:ℤ) :=
  (product_box (gval ⟨19,by decide⟩) (gval ⟨19,by decide⟩)).trans norm_checked_19

theorem cross_19 : ipair 32 32 A (G ⟨19,by decide⟩) H=(9753104033626062239693979592147537050912995504371265024:ℤ) :=
  (product_box (gval ⟨19,by decide⟩) hval).trans cross_checked_19

theorem trace_19 : (B:ℤ)*ipair 32 32 A (G ⟨19,by decide⟩) (G ⟨19,by decide⟩)≤(tr ⟨19,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨19,by decide⟩) := by
  rw [norm_19]
  decide +kernel

theorem err_19 : 8*(ipair 32 32 A (G ⟨19,by decide⟩) H-(M:ℤ)*β ⟨19,by decide⟩*P ⟨19,by decide⟩)^2≤(err ⟨19,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨19,by decide⟩) := by
  rw [cross_19]
  decide +kernel

theorem norm_20 : ipair 32 32 A (G ⟨20,by decide⟩) (G ⟨20,by decide⟩)=(51715026702552558297626450280674674704391040566910912431182164864:ℤ) :=
  (product_box (gval ⟨20,by decide⟩) (gval ⟨20,by decide⟩)).trans norm_checked_20

theorem cross_20 : ipair 32 32 A (G ⟨20,by decide⟩) H=(1187736698486784000000000000:ℤ) :=
  (product_box (gval ⟨20,by decide⟩) hval).trans cross_checked_20

theorem trace_20 : (B:ℤ)*ipair 32 32 A (G ⟨20,by decide⟩) (G ⟨20,by decide⟩)≤(tr ⟨20,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨20,by decide⟩) := by
  rw [norm_20]
  decide +kernel

theorem err_20 : 8*(ipair 32 32 A (G ⟨20,by decide⟩) H-(M:ℤ)*β ⟨20,by decide⟩*P ⟨20,by decide⟩)^2≤(err ⟨20,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨20,by decide⟩) := by
  rw [cross_20]
  decide +kernel

theorem norm_21 : ipair 32 32 A (G ⟨21,by decide⟩) (G ⟨21,by decide⟩)=(51715026702552558297627577817734545678534285968006673278041936128:ℤ) :=
  (product_box (gval ⟨21,by decide⟩) (gval ⟨21,by decide⟩)).trans norm_checked_21

theorem cross_21 : ipair 32 32 A (G ⟨21,by decide⟩) H=(-1241147838038016000000000000:ℤ) :=
  (product_box (gval ⟨21,by decide⟩) hval).trans cross_checked_21

theorem trace_21 : (B:ℤ)*ipair 32 32 A (G ⟨21,by decide⟩) (G ⟨21,by decide⟩)≤(tr ⟨21,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨21,by decide⟩) := by
  rw [norm_21]
  decide +kernel

theorem err_21 : 8*(ipair 32 32 A (G ⟨21,by decide⟩) H-(M:ℤ)*β ⟨21,by decide⟩*P ⟨21,by decide⟩)^2≤(err ⟨21,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨21,by decide⟩) := by
  rw [cross_21]
  decide +kernel

theorem norm_22 : ipair 32 32 A (G ⟨22,by decide⟩) (G ⟨22,by decide⟩)=(14962438354797881268459216850878291504849781755533264780835422464:ℤ) :=
  (product_box (gval ⟨22,by decide⟩) (gval ⟨22,by decide⟩)).trans norm_checked_22

theorem cross_22 : ipair 32 32 A (G ⟨22,by decide⟩) H=(5183746836059532753979607361317516506430792385399629824:ℤ) :=
  (product_box (gval ⟨22,by decide⟩) hval).trans cross_checked_22

theorem trace_22 : (B:ℤ)*ipair 32 32 A (G ⟨22,by decide⟩) (G ⟨22,by decide⟩)≤(tr ⟨22,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨22,by decide⟩) := by
  rw [norm_22]
  decide +kernel

theorem err_22 : 8*(ipair 32 32 A (G ⟨22,by decide⟩) H-(M:ℤ)*β ⟨22,by decide⟩*P ⟨22,by decide⟩)^2≤(err ⟨22,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨22,by decide⟩) := by
  rw [cross_22]
  decide +kernel

theorem residual : ∀ e i,G e i=(M:ℤ)*χ e i-integerOp 32 32 (field e) i.1 i.2 := by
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
  · exact residual_18
  · exact residual_19
  · exact residual_20
  · exact residual_21
  · exact residual_22

theorem traces : ∀ e,(B:ℤ)*ipair 32 32 A (G e) (G e)≤(tr e:ℤ)*((M:ℤ)^2*β e) := by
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
  · exact trace_18
  · exact trace_19
  · exact trace_20
  · exact trace_21
  · exact trace_22

theorem errors : ∀ e,8*(ipair 32 32 A (G e) H-(M:ℤ)*β e*P e)^2≤(err e:ℤ)*((M:ℤ)^2*β e) := by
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
  · exact err_18
  · exact err_19
  · exact err_20
  · exact err_21
  · exact err_22

theorem rect : (row 0).Rect 32 32 := by
  apply rect_of_contra (row 0) (Free.Stability.Hermite.checked 0 (by decide)) 32 32 weights_positive
  exact Strichartz.Med.Local55.integer_certificate 32 32 mass M B full di A χ₀ H χ G
    rep₀ rep field₀ field β₀ m₀ q₀ β m q tr err P
    hM hB ha hd hb hb₀ hq hq₀ hmass₀ hmass features₀ features split main_residual residual
    traces errors trace cost
end Strichartz.Med.Scalar64.Row0_32_32
#print axioms Strichartz.Med.Scalar64.Row0_32_32.rect

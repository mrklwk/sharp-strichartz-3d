module

public import Strichartz.CoreBridge64
import all Strichartz.CoreBridge64
public import Strichartz.Fast65A036B035
import all Strichartz.Fast65A036B035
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
namespace Strichartz.Med.Scalar64.Row0_36_35
open Finset Free.Stability.Hermite
open Strichartz.Med.Resolvent32 Strichartz.Med.Resolvent33 Strichartz.Med.Local44
open Strichartz.Med.Local55
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable def full (i j : ℕ) : ℕ := delta (Finite30.fastCost (row 0) 36 35 i j)

theorem product_box (v w : ℕ → ℕ → ℤ) :
    ipair 36 35 A (fun i => v i.1 i.2) (fun i => w i.1 i.2) =
      Medium.total 37 (fun i => Medium.total 36 (fun j =>
        (weighted i j:ℤ)*v i j*w i j)) := by
  simpa only [ipair,A] using (sum_box 36 35
    (fun i j => (weighted i j:ℤ)*v i j*w i j))

theorem hM : 0<M := by decide +kernel

theorem hB : 0<B := by decide +kernel

theorem ha : ∀ i,0<A i := by decide +kernel

theorem hd : ∀ i : Y,B*Resolvent32.p 36 35 i≤A i*di i := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel

theorem hb : ∀ e,0<β e := by decide +kernel

theorem hb₀ : 0<β₀ := by decide +kernel

theorem hq : ∀ e,q e*β e≤B*m e := by decide +kernel

theorem hq₀ : q₀*β₀≤B*m₀ := by decide +kernel

theorem hmass₀ : m₀=∑ i : Y,Resolvent32.p 36 35 i*χ₀ i := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel

theorem hmass : ∀ e,m e=∑ i : Y,Resolvent32.p 36 35 i*χ e i := by
  simp only [Resolvent32.p,Nat.choose_eq_fast_choose]
  decide +kernel

theorem grouped₀ : ∀ i,χ₀ i≠0 → rep₀=i ∨ rep₀=reflection 36 35 i := by decide +kernel

theorem grouped : ∀ e i,χ e i≠0 → rep e=i ∨ rep e=reflection 36 35 i := by decide +kernel

theorem features₀ : ∀ i r,χ₀ i≠0 → f 36 35 i r=f 36 35 rep₀ r := by
  intro i r hi
  rcases grouped₀ i hi with h | h
  · rw [h]
  · rw [h,feature_reflection]

theorem features : ∀ e i r,χ e i≠0 → f 36 35 i r=f 36 35 (rep e) r := by
  intro e i r hi
  rcases grouped e i hi with h | h
  · rw [h]
  · rw [h,feature_reflection]

theorem split : ∀ i : Y,di i+full i.1 i.2=mass+q₀*χ₀ i+∑ e,q e*χ e i := by decide +kernel

theorem weights_positive : tests 36 35 (Finite30.fastCost (row 0) 36 35)=true := Strichartz.Short65.test_pos _ _ (by decide +kernel)

theorem trace : 8*(∑ e,tr e)≤7*B := by decide +kernel

theorem main_residual : ∀ i : Y,H i=(M:ℤ)*χ₀ i+(∑ e,P e*χ e i)-
    integerOp 36 35 field₀ i.1 i.2  := by
  intro i
  have hs : (∑ e : E, P e*χ e i) = (Strichartz.Core64.total 18 (fun e => ps.get e * (if group i=e+1 then 1 else 0))) := by
    simp only [P, χ, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Strichartz.CoreBridge64.sum_fin_total 18 (fun e : Nat => ps.get e * (if group i=e+1 then (1:Int) else 0))
  rw [hs]
  exact core_main_residual i


theorem main_norm : ipair 36 35 A H H=(1938695121673676912610041844872380285416017832950:ℤ) :=
  (product_box hval hval).trans main_norm_checked

theorem cost : ipair 36 35 A H H+(∑ e,(err e:ℤ))≤(M:ℤ)^2*β₀+∑ e,(β e:ℤ)*P e^2 := by
  rw [main_norm]
  decide +kernel

theorem norm_0 : ipair 36 35 A (G ⟨0,by decide⟩) (G ⟨0,by decide⟩)=(51785672566503267545754822362197112502644719643684964:ℤ) :=
  (product_box (gval ⟨0,by decide⟩) (gval ⟨0,by decide⟩)).trans norm_checked_0

theorem cross_0 : ipair 36 35 A (G ⟨0,by decide⟩) H=(31582986185007394649063653850197074059477971408736:ℤ) :=
  (product_box (gval ⟨0,by decide⟩) hval).trans cross_checked_0

theorem trace_0 : (B:ℤ)*ipair 36 35 A (G ⟨0,by decide⟩) (G ⟨0,by decide⟩)≤(tr ⟨0,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨0,by decide⟩) := by
  rw [norm_0]
  decide +kernel

theorem err_0 : 8*(ipair 36 35 A (G ⟨0,by decide⟩) H-(M:ℤ)*β ⟨0,by decide⟩*P ⟨0,by decide⟩)^2≤(err ⟨0,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨0,by decide⟩) := by
  rw [cross_0]
  decide +kernel

theorem norm_1 : ipair 36 35 A (G ⟨1,by decide⟩) (G ⟨1,by decide⟩)=(85909215435444174731277744995691445060127897648715556906126898736:ℤ) :=
  (product_box (gval ⟨1,by decide⟩) (gval ⟨1,by decide⟩)).trans norm_checked_1

theorem cross_1 : ipair 36 35 A (G ⟨1,by decide⟩) H=(54896804789853551882361485056557391611958129943621840320:ℤ) :=
  (product_box (gval ⟨1,by decide⟩) hval).trans cross_checked_1

theorem trace_1 : (B:ℤ)*ipair 36 35 A (G ⟨1,by decide⟩) (G ⟨1,by decide⟩)≤(tr ⟨1,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨1,by decide⟩) := by
  rw [norm_1]
  decide +kernel

theorem err_1 : 8*(ipair 36 35 A (G ⟨1,by decide⟩) H-(M:ℤ)*β ⟨1,by decide⟩*P ⟨1,by decide⟩)^2≤(err ⟨1,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨1,by decide⟩) := by
  rw [cross_1]
  decide +kernel

theorem norm_2 : ipair 36 35 A (G ⟨2,by decide⟩) (G ⟨2,by decide⟩)=(254696011859406484927938717002052583581306782906007635866576647608:ℤ) :=
  (product_box (gval ⟨2,by decide⟩) (gval ⟨2,by decide⟩)).trans norm_checked_2

theorem cross_2 : ipair 36 35 A (G ⟨2,by decide⟩) H=(155057348100417724698086135618506031720124395073534018416:ℤ) :=
  (product_box (gval ⟨2,by decide⟩) hval).trans cross_checked_2

theorem trace_2 : (B:ℤ)*ipair 36 35 A (G ⟨2,by decide⟩) (G ⟨2,by decide⟩)≤(tr ⟨2,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨2,by decide⟩) := by
  rw [norm_2]
  decide +kernel

theorem err_2 : 8*(ipair 36 35 A (G ⟨2,by decide⟩) H-(M:ℤ)*β ⟨2,by decide⟩*P ⟨2,by decide⟩)^2≤(err ⟨2,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨2,by decide⟩) := by
  rw [cross_2]
  decide +kernel

theorem norm_3 : ipair 36 35 A (G ⟨3,by decide⟩) (G ⟨3,by decide⟩)=(555633323170123762985536032114267712736524326185576862493112915536:ℤ) :=
  (product_box (gval ⟨3,by decide⟩) (gval ⟨3,by decide⟩)).trans norm_checked_3

theorem cross_3 : ipair 36 35 A (G ⟨3,by decide⟩) H=(142942775130748986540635451645068439770488422409560444192:ℤ) :=
  (product_box (gval ⟨3,by decide⟩) hval).trans cross_checked_3

theorem trace_3 : (B:ℤ)*ipair 36 35 A (G ⟨3,by decide⟩) (G ⟨3,by decide⟩)≤(tr ⟨3,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨3,by decide⟩) := by
  rw [norm_3]
  decide +kernel

theorem err_3 : 8*(ipair 36 35 A (G ⟨3,by decide⟩) H-(M:ℤ)*β ⟨3,by decide⟩*P ⟨3,by decide⟩)^2≤(err ⟨3,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨3,by decide⟩) := by
  rw [cross_3]
  decide +kernel

theorem norm_4 : ipair 36 35 A (G ⟨4,by decide⟩) (G ⟨4,by decide⟩)=(1413714911075560959170299930341637403832885975795490719046937305848:ℤ) :=
  (product_box (gval ⟨4,by decide⟩) (gval ⟨4,by decide⟩)).trans norm_checked_4

theorem cross_4 : ipair 36 35 A (G ⟨4,by decide⟩) H=(348549817869900126584266724816325577534414926677107369392:ℤ) :=
  (product_box (gval ⟨4,by decide⟩) hval).trans cross_checked_4

theorem trace_4 : (B:ℤ)*ipair 36 35 A (G ⟨4,by decide⟩) (G ⟨4,by decide⟩)≤(tr ⟨4,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨4,by decide⟩) := by
  rw [norm_4]
  decide +kernel

theorem err_4 : 8*(ipair 36 35 A (G ⟨4,by decide⟩) H-(M:ℤ)*β ⟨4,by decide⟩*P ⟨4,by decide⟩)^2≤(err ⟨4,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨4,by decide⟩) := by
  rw [cross_4]
  decide +kernel

theorem norm_5 : ipair 36 35 A (G ⟨5,by decide⟩) (G ⟨5,by decide⟩)=(2753345412482443369870102340488995207042961396180043838440633928456:ℤ) :=
  (product_box (gval ⟨5,by decide⟩) (gval ⟨5,by decide⟩)).trans norm_checked_5

theorem cross_5 : ipair 36 35 A (G ⟨5,by decide⟩) H=(325572365951299393707510822066654556639248910279326958608:ℤ) :=
  (product_box (gval ⟨5,by decide⟩) hval).trans cross_checked_5

theorem trace_5 : (B:ℤ)*ipair 36 35 A (G ⟨5,by decide⟩) (G ⟨5,by decide⟩)≤(tr ⟨5,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨5,by decide⟩) := by
  rw [norm_5]
  decide +kernel

theorem err_5 : 8*(ipair 36 35 A (G ⟨5,by decide⟩) H-(M:ℤ)*β ⟨5,by decide⟩*P ⟨5,by decide⟩)^2≤(err ⟨5,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨5,by decide⟩) := by
  rw [cross_5]
  decide +kernel

theorem norm_6 : ipair 36 35 A (G ⟨6,by decide⟩) (G ⟨6,by decide⟩)=(6053176021959355978574964838290823691061093658682665689106749245664:ℤ) :=
  (product_box (gval ⟨6,by decide⟩) (gval ⟨6,by decide⟩)).trans norm_checked_6

theorem cross_6 : ipair 36 35 A (G ⟨6,by decide⟩) H=(690607648235503409988491770593120207187943177085122818624:ℤ) :=
  (product_box (gval ⟨6,by decide⟩) hval).trans cross_checked_6

theorem trace_6 : (B:ℤ)*ipair 36 35 A (G ⟨6,by decide⟩) (G ⟨6,by decide⟩)≤(tr ⟨6,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨6,by decide⟩) := by
  rw [norm_6]
  decide +kernel

theorem err_6 : 8*(ipair 36 35 A (G ⟨6,by decide⟩) H-(M:ℤ)*β ⟨6,by decide⟩*P ⟨6,by decide⟩)^2≤(err ⟨6,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨6,by decide⟩) := by
  rw [cross_6]
  decide +kernel

theorem norm_7 : ipair 36 35 A (G ⟨7,by decide⟩) (G ⟨7,by decide⟩)=(10569796093522030459791120380161945194740915237391420942456612449312:ℤ) :=
  (product_box (gval ⟨7,by decide⟩) (gval ⟨7,by decide⟩)).trans norm_checked_7

theorem cross_7 : ipair 36 35 A (G ⟨7,by decide⟩) H=(652893173715232887972467425323354530557813783191735787072:ℤ) :=
  (product_box (gval ⟨7,by decide⟩) hval).trans cross_checked_7

theorem trace_7 : (B:ℤ)*ipair 36 35 A (G ⟨7,by decide⟩) (G ⟨7,by decide⟩)≤(tr ⟨7,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨7,by decide⟩) := by
  rw [norm_7]
  decide +kernel

theorem err_7 : 8*(ipair 36 35 A (G ⟨7,by decide⟩) H-(M:ℤ)*β ⟨7,by decide⟩*P ⟨7,by decide⟩)^2≤(err ⟨7,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨7,by decide⟩) := by
  rw [cross_7]
  decide +kernel

theorem norm_8 : ipair 36 35 A (G ⟨8,by decide⟩) (G ⟨8,by decide⟩)=(20227256335625053927430339837242304137204810924794209154274375190872:ℤ) :=
  (product_box (gval ⟨8,by decide⟩) (gval ⟨8,by decide⟩)).trans norm_checked_8

theorem cross_8 : ipair 36 35 A (G ⟨8,by decide⟩) H=(1211996824553781622052829701768131731453448370259019615728:ℤ) :=
  (product_box (gval ⟨8,by decide⟩) hval).trans cross_checked_8

theorem trace_8 : (B:ℤ)*ipair 36 35 A (G ⟨8,by decide⟩) (G ⟨8,by decide⟩)≤(tr ⟨8,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨8,by decide⟩) := by
  rw [norm_8]
  decide +kernel

theorem err_8 : 8*(ipair 36 35 A (G ⟨8,by decide⟩) H-(M:ℤ)*β ⟨8,by decide⟩*P ⟨8,by decide⟩)^2≤(err ⟨8,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨8,by decide⟩) := by
  rw [cross_8]
  decide +kernel

theorem norm_9 : ipair 36 35 A (G ⟨9,by decide⟩) (G ⟨9,by decide⟩)=(31713890188401171696170591668420743913126527811895617276590262388888:ℤ) :=
  (product_box (gval ⟨9,by decide⟩) (gval ⟨9,by decide⟩)).trans norm_checked_9

theorem cross_9 : ipair 36 35 A (G ⟨9,by decide⟩) H=(1158697691766007873800794795358832462345775360140523483408:ℤ) :=
  (product_box (gval ⟨9,by decide⟩) hval).trans cross_checked_9

theorem trace_9 : (B:ℤ)*ipair 36 35 A (G ⟨9,by decide⟩) (G ⟨9,by decide⟩)≤(tr ⟨9,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨9,by decide⟩) := by
  rw [norm_9]
  decide +kernel

theorem err_9 : 8*(ipair 36 35 A (G ⟨9,by decide⟩) H-(M:ℤ)*β ⟨9,by decide⟩*P ⟨9,by decide⟩)^2≤(err ⟨9,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨9,by decide⟩) := by
  rw [cross_9]
  decide +kernel

theorem norm_10 : ipair 36 35 A (G ⟨10,by decide⟩) (G ⟨10,by decide⟩)=(53210143516696290307286390718547123560107029324477820875150262328160:ℤ) :=
  (product_box (gval ⟨10,by decide⟩) (gval ⟨10,by decide⟩)).trans norm_checked_10

theorem cross_10 : ipair 36 35 A (G ⟨10,by decide⟩) H=(1891061131867285811895355340839743217108764675022943600416:ℤ) :=
  (product_box (gval ⟨10,by decide⟩) hval).trans cross_checked_10

theorem trace_10 : (B:ℤ)*ipair 36 35 A (G ⟨10,by decide⟩) (G ⟨10,by decide⟩)≤(tr ⟨10,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨10,by decide⟩) := by
  rw [norm_10]
  decide +kernel

theorem err_10 : 8*(ipair 36 35 A (G ⟨10,by decide⟩) H-(M:ℤ)*β ⟨10,by decide⟩*P ⟨10,by decide⟩)^2≤(err ⟨10,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨10,by decide⟩) := by
  rw [cross_10]
  decide +kernel

theorem norm_11 : ipair 36 35 A (G ⟨11,by decide⟩) (G ⟨11,by decide⟩)=(74895197767215470525463720044165459772975637375880557507824656367744:ℤ) :=
  (product_box (gval ⟨11,by decide⟩) (gval ⟨11,by decide⟩)).trans norm_checked_11

theorem cross_11 : ipair 36 35 A (G ⟨11,by decide⟩) H=(1827080397743646740340135908593925123795057376211549891072:ℤ) :=
  (product_box (gval ⟨11,by decide⟩) hval).trans cross_checked_11

theorem trace_11 : (B:ℤ)*ipair 36 35 A (G ⟨11,by decide⟩) (G ⟨11,by decide⟩)≤(tr ⟨11,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨11,by decide⟩) := by
  rw [norm_11]
  decide +kernel

theorem err_11 : 8*(ipair 36 35 A (G ⟨11,by decide⟩) H-(M:ℤ)*β ⟨11,by decide⟩*P ⟨11,by decide⟩)^2≤(err ⟨11,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨11,by decide⟩) := by
  rw [cross_11]
  decide +kernel

theorem norm_12 : ipair 36 35 A (G ⟨12,by decide⟩) (G ⟨12,by decide⟩)=(111012324833996175223012638970099988056647714660840143456720709278640:ℤ) :=
  (product_box (gval ⟨12,by decide⟩) (gval ⟨12,by decide⟩)).trans norm_checked_12

theorem cross_12 : ipair 36 35 A (G ⟨12,by decide⟩) H=(2630683353222398145950185963596081616344653286566065506400:ℤ) :=
  (product_box (gval ⟨12,by decide⟩) hval).trans cross_checked_12

theorem trace_12 : (B:ℤ)*ipair 36 35 A (G ⟨12,by decide⟩) (G ⟨12,by decide⟩)≤(tr ⟨12,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨12,by decide⟩) := by
  rw [norm_12]
  decide +kernel

theorem err_12 : 8*(ipair 36 35 A (G ⟨12,by decide⟩) H-(M:ℤ)*β ⟨12,by decide⟩*P ⟨12,by decide⟩)^2≤(err ⟨12,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨12,by decide⟩) := by
  rw [cross_12]
  decide +kernel

theorem norm_13 : ipair 36 35 A (G ⟨13,by decide⟩) (G ⟨13,by decide⟩)=(140018886479901358843577165850625636064761041457802839871937348491440:ℤ) :=
  (product_box (gval ⟨13,by decide⟩) (gval ⟨13,by decide⟩)).trans norm_checked_13

theorem cross_13 : ipair 36 35 A (G ⟨13,by decide⟩) H=(2567543010128854428162025810465185919595243965898451765024:ℤ) :=
  (product_box (gval ⟨13,by decide⟩) hval).trans cross_checked_13

theorem trace_13 : (B:ℤ)*ipair 36 35 A (G ⟨13,by decide⟩) (G ⟨13,by decide⟩)≤(tr ⟨13,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨13,by decide⟩) := by
  rw [norm_13]
  decide +kernel

theorem err_13 : 8*(ipair 36 35 A (G ⟨13,by decide⟩) H-(M:ℤ)*β ⟨13,by decide⟩*P ⟨13,by decide⟩)^2≤(err ⟨13,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨13,by decide⟩) := by
  rw [cross_13]
  decide +kernel

theorem norm_14 : ipair 36 35 A (G ⟨14,by decide⟩) (G ⟨14,by decide⟩)=(184397827048802665807282157767852996673751036277383485632384521909952:ℤ) :=
  (product_box (gval ⟨14,by decide⟩) (gval ⟨14,by decide⟩)).trans norm_checked_14

theorem cross_14 : ipair 36 35 A (G ⟨14,by decide⟩) H=(3269494276685051279878284613530837813063244845784646768576:ℤ) :=
  (product_box (gval ⟨14,by decide⟩) hval).trans cross_checked_14

theorem trace_14 : (B:ℤ)*ipair 36 35 A (G ⟨14,by decide⟩) (G ⟨14,by decide⟩)≤(tr ⟨14,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨14,by decide⟩) := by
  rw [norm_14]
  decide +kernel

theorem err_14 : 8*(ipair 36 35 A (G ⟨14,by decide⟩) H-(M:ℤ)*β ⟨14,by decide⟩*P ⟨14,by decide⟩)^2≤(err ⟨14,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨14,by decide⟩) := by
  rw [cross_14]
  decide +kernel

theorem norm_15 : ipair 36 35 A (G ⟨15,by decide⟩) (G ⟨15,by decide⟩)=(207988999773148169381319229486562706763231865115340610889568416264960:ℤ) :=
  (product_box (gval ⟨15,by decide⟩) (gval ⟨15,by decide⟩)).trans norm_checked_15

theorem cross_15 : ipair 36 35 A (G ⟨15,by decide⟩) H=(3222527878263728195562714358236035339214590792193170755264:ℤ) :=
  (product_box (gval ⟨15,by decide⟩) hval).trans cross_checked_15

theorem trace_15 : (B:ℤ)*ipair 36 35 A (G ⟨15,by decide⟩) (G ⟨15,by decide⟩)≤(tr ⟨15,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨15,by decide⟩) := by
  rw [norm_15]
  decide +kernel

theorem err_15 : 8*(ipair 36 35 A (G ⟨15,by decide⟩) H-(M:ℤ)*β ⟨15,by decide⟩*P ⟨15,by decide⟩)^2≤(err ⟨15,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨15,by decide⟩) := by
  rw [cross_15]
  decide +kernel

theorem norm_16 : ipair 36 35 A (G ⟨16,by decide⟩) (G ⟨16,by decide⟩)=(244608824468336285432993346766791170220775972125106288961446768830816:ℤ) :=
  (product_box (gval ⟨16,by decide⟩) (gval ⟨16,by decide⟩)).trans norm_checked_16

theorem cross_16 : ipair 36 35 A (G ⟨16,by decide⟩) H=(3635013410649425663888293874284506319770856742875180611040:ℤ) :=
  (product_box (gval ⟨16,by decide⟩) hval).trans cross_checked_16

theorem trace_16 : (B:ℤ)*ipair 36 35 A (G ⟨16,by decide⟩) (G ⟨16,by decide⟩)≤(tr ⟨16,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨16,by decide⟩) := by
  rw [norm_16]
  decide +kernel

theorem err_16 : 8*(ipair 36 35 A (G ⟨16,by decide⟩) H-(M:ℤ)*β ⟨16,by decide⟩*P ⟨16,by decide⟩)^2≤(err ⟨16,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨16,by decide⟩) := by
  rw [cross_16]
  decide +kernel

theorem norm_17 : ipair 36 35 A (G ⟨17,by decide⟩) (G ⟨17,by decide⟩)=(246140840630494003048573440979318010343679801667528052440742303077216:ℤ) :=
  (product_box (gval ⟨17,by decide⟩) (gval ⟨17,by decide⟩)).trans norm_checked_17

theorem cross_17 : ipair 36 35 A (G ⟨17,by decide⟩) H=(3617587081666924567178606575740572559676658478590731120800:ℤ) :=
  (product_box (gval ⟨17,by decide⟩) hval).trans cross_checked_17

theorem trace_17 : (B:ℤ)*ipair 36 35 A (G ⟨17,by decide⟩) (G ⟨17,by decide⟩)≤(tr ⟨17,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨17,by decide⟩) := by
  rw [norm_17]
  decide +kernel

theorem err_17 : 8*(ipair 36 35 A (G ⟨17,by decide⟩) H-(M:ℤ)*β ⟨17,by decide⟩*P ⟨17,by decide⟩)^2≤(err ⟨17,by decide⟩:ℤ)*((M:ℤ)^2*β ⟨17,by decide⟩) := by
  rw [cross_17]
  decide +kernel

theorem residual : ∀ e i,G e i=(M:ℤ)*χ e i-integerOp 36 35 (field e) i.1 i.2 := by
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

theorem traces : ∀ e,(B:ℤ)*ipair 36 35 A (G e) (G e)≤(tr e:ℤ)*((M:ℤ)^2*β e) := by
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

theorem errors : ∀ e,8*(ipair 36 35 A (G e) H-(M:ℤ)*β e*P e)^2≤(err e:ℤ)*((M:ℤ)^2*β e) := by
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

theorem rect : (row 0).Rect 36 35 := by
  apply rect_of_contra (row 0) (Free.Stability.Hermite.checked 0 (by decide)) 36 35 weights_positive
  exact Strichartz.Med.Local55.integer_certificate 36 35 mass M B full di A χ₀ H χ G
    rep₀ rep field₀ field β₀ m₀ q₀ β m q tr err P
    hM hB ha hd hb hb₀ hq hq₀ hmass₀ hmass features₀ features split main_residual residual
    traces errors trace cost
end Strichartz.Med.Scalar64.Row0_36_35
#print axioms Strichartz.Med.Scalar64.Row0_36_35.rect

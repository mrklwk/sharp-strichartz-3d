module

public import Strichartz.Finite31MatrixReindex
import all Strichartz.Finite31MatrixReindex
public import Strichartz.Finite31StoreAVectors
import all Strichartz.Finite31StoreAVectors
public import Strichartz.Finite31LowKq
import all Strichartz.Finite31LowKq
public import Strichartz.Finite31TriangularTrace
import all Strichartz.Finite31TriangularTrace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.Hermite.Finite42.VectorLow_0_10_0
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 10 0
def ordering : List Index := [(0, 0), (2, 0), (3, 0), (4, 0), (5, 0)]
def rep (k : Fin 5) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 5, ordering.getD k.val (0,0) ∈ reps 10 0 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def position (i : X) : Fin 5 := ⟨loc i, by
  have h : ∀ i : X, loc i < 5 := by decide +kernel
  exact h i⟩
def denominator : ℤ := 2022060500000000000000000

noncomputable def table00 : Array (Array ℤ) := #[#[(Int.ofNat 384570471681992649831418489850)],#[(Int.ofNat 131847844163358731428970811856),(Int.ofNat 180378907877528385474501176296)],#[(Int.negSucc 34075868095776824372166565655),(Int.ofNat 70807204264996046940982812769),(Int.ofNat 53499577023939863403960085667)],#[(Int.negSucc 7918815315628959771169883985),(Int.negSucc 25428496532957774792073565344),(Int.negSucc 13096512320104213125446120126),(Int.ofNat 6611918232466246414028859726)],#[(Int.negSucc 14331353793749999999999999999),(Int.negSucc 27808794012093271672828238859),(Int.negSucc 13113616736338744775420201209),(Int.ofNat 4360388638455412923670259312),(Int.ofNat 5699611207545991932182191200)]]
noncomputable def state00 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 0 table00

noncomputable def table01 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 51984547673418461773235629730612760559755704885673186430864)],#[(Int.ofNat 0),(Int.ofNat 31723189689095881832174896958810252572803139043320924112186),(Int.ofNat 19413192784402868985649953189150055330293771137752011269614)],#[(Int.ofNat 0),(Int.negSucc 8734970178150020732467634382319645823279659471873440910233),(Int.negSucc 5306372426501694905335200064999934980805528054937602195765),(Int.ofNat 2480040877379271729111150323315841423627115466727705532904)],#[(Int.ofNat 0),(Int.negSucc 8804882928489772349667319422653302495004777771416285570999),(Int.negSucc 5531463095260399901040811308987671877995346379201342718499),(Int.ofNat 1563389371491955166106455088715879480376397804540939983200),(Int.ofNat 1986514468928301304425584797667639663787689822567959320000)]]
noncomputable def state01 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 1 table01

noncomputable def table02 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 7346590421615184827127849461160067868136336600213441112094295784182077787635388610614)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 3254918418940085147016075699758934107782818490404692204891774634172586469856108346602),(Int.ofNat 136838637087287315848985991343668088799135449001354629736710836361794429389044367436038)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.negSucc 21404752196790799203779051751708255858496548189824171606105485283400546742589189397479),(Int.ofNat 11341743147626903095109648309846420531474345856406880937975220548910672394453069712328),(Int.ofNat 66937257603112979197579250943719870911079041162751595475193724683610470774151340136800)]]
noncomputable def state02 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 2 table02

noncomputable def table03 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 19134588471701038962044020163438733156201312754875691271934223161443260472442959714622945066046801899539647935302)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 2943064248863114773817499109259393618519809907881927696994333272711476167939136987043110172306600690465326462468),(Int.ofNat 646292032033528877887093069956769961377696429140790632953860459478136139956241185694221423006853277016917923200)]]
noncomputable def state03 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 3 table03

noncomputable def table04 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 504302632914473584656869566572476051687733995010797168316398851358532445345591206504798735160689673086381496322649361674798502290516631784)]]
noncomputable def state04 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 4 table04

noncomputable def table05 : Array (Array ℤ) := #[#[(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)],#[(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0),(Int.ofNat 0)]]
noncomputable def state05 : Bareiss.ZMat (Fin 5) := Bareiss.Finite31.trailingTable 5 5 table05

theorem covered : ∀ i : X, ∃ k : Fin 5, rep k = i := by decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base00")
theorem baseRow00 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨0,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 10 0 (rep ⟨0,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base01")
theorem baseRow01 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨1,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 10 0 (rep ⟨1,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base02")
theorem baseRow02 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨2,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 10 0 (rep ⟨2,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base03")
theorem baseRow03 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨3,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 10 0 (rep ⟨3,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start base04")
theorem baseRow04 : ∀ k : Fin 5,
    Bareiss.lift state00 1 denominator (position (rep ⟨4,by decide⟩)) (position (rep k)) =
      (data 0).matrix (row 0) 10 0 (rep ⟨4,by decide⟩) (rep k) := by
  simp only [data,←Squares.Finite31.storeARows_matrix]
  simp only [Squares.Finite31.Rows.matrix,Squares.kernel,Squares.fold,Squares.P,Squares.kr,←Finite31.lowKq_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator (position i) (position k) =
    (data 0).matrix (row 0) 10 0 i k := by
  intro i k
  obtain ⟨v,rfl⟩ := covered i
  obtain ⟨w,rfl⟩ := covered k
  fin_cases v
  · exact baseRow00 w
  · exact baseRow01 w
  · exact baseRow02 w
  · exact baseRow03 w
  · exact baseRow04 w

theorem step00 : Bareiss.FiniteNext.Step state00 state01 ⟨0,by decide⟩ 1 := by
  exact Bareiss.Finite31.step_tables ⟨0,by decide⟩ table00 table01 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step01 : Bareiss.FiniteNext.Step state01 state02 ⟨1,by decide⟩ (state00 ⟨0,by decide⟩ ⟨0,by decide⟩) := by
  exact Bareiss.Finite31.step_tables ⟨1,by decide⟩ table01 table02 (state00 ⟨0,by decide⟩ ⟨0,by decide⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step02 : Bareiss.FiniteNext.Step state02 state03 ⟨2,by decide⟩ (state01 ⟨1,by decide⟩ ⟨1,by decide⟩) := by
  exact Bareiss.Finite31.step_tables ⟨2,by decide⟩ table02 table03 (state01 ⟨1,by decide⟩ ⟨1,by decide⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step03 : Bareiss.FiniteNext.Step state03 state04 ⟨3,by decide⟩ (state02 ⟨2,by decide⟩ ⟨2,by decide⟩) := by
  exact Bareiss.Finite31.step_tables ⟨3,by decide⟩ table03 table04 (state02 ⟨2,by decide⟩ ⟨2,by decide⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem step04 : Bareiss.FiniteNext.Step state04 state05 ⟨4,by decide⟩ (state03 ⟨3,by decide⟩ ⟨3,by decide⟩) := by
  exact Bareiss.Finite31.step_tables ⟨4,by decide⟩ table04 table05 (state03 ⟨3,by decide⟩ ⟨3,by decide⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start trace")
theorem run00 : Bareiss.run state00 1 [(⟨0,by decide⟩ : Fin 5),(⟨1,by decide⟩ : Fin 5),(⟨2,by decide⟩ : Fin 5),(⟨3,by decide⟩ : Fin 5),(⟨4,by decide⟩ : Fin 5)] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step00
  apply Bareiss.FiniteNext.run_cons_of_step step01
  apply Bareiss.FiniteNext.run_cons_of_step step02
  apply Bareiss.FiniteNext.run_cons_of_step step03
  apply Bareiss.FiniteNext.run_cons_of_step step04
  exact Bareiss.FiniteNext.run_nil_of_zero (by decide +kernel)

 run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "start good")
theorem good : Good 0 10 0 := by
  exact Good.of_scaled_trace_on31 state00 denominator _ position (by decide)
    (fun i k => (base i k).symm) run00

#print axioms good
end Strichartz.Free.Stability.Hermite.Finite42.VectorLow_0_10_0

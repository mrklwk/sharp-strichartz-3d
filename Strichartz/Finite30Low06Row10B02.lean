module

public import Strichartz.Finite30Trace
import all Strichartz.Finite30Trace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact kernel certificate for row 10, bidegree (4,2). -/
namespace Strichartz.Free.Stability.Hermite.Finite30.Low_10_4_2
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 4 2
def ordering : List Index := [(0, 0), (0, 2), (1, 2), (2, 0), (2, 1)]
def rep (k : Fin 5) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 5, ordering.getD k.val (0,0) ∈ reps 4 2 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def denominator : ℕ := 1573605000000000000000000

def state00 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 0 88 312369211507430236344781208169357453273374928198043053705778002888771895604205633667386545372069959590936280895765747621812283029801679029951377828987974241970848814187528145292169834633926236350330538773599062068368062951905352300910651323327619606371715004931495813634009563768904124780619586241778244063983812164178866559379167668240415357401596199329217252534688863929208872380856802860776380 (loc i) (loc k)

def state01 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 1 171 7645047952288195916231162573383191087558512473339048750138696051554704054637861434011303103878302245227284363351011047355326033696169609650490374279061576144482288355195760163293170157425166870745167561070541568207972045596732939755878828726625674025988720934414142607669533234339661389800964081669592490656897607464162247411027807033354914702348453379265846161560099707521954899992832953782138734839628524727411341932689944863229939599487657984277976494275333701284962816900338805141233718947027114680074974680 (loc i) (loc k)

def state02 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 2 255 14568410127787813692100294739890486828944135312926620350538516554192113334878058027981140570192734839504995274205221196899472147535701279050356556024600853577353735964083382838636200712174123016039306706455461167970846038007532633065371726765243130310029418639088823081020079048787964186678407339097884554517929580501833072411796686297296551799395048379877865821080941162926774277515247211270376104812279950232187903322127824176949721392797065154970065593156 (loc i) (loc k)

def state03 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 3 336 4859427462247651034208093218098349305324511062829927404813502829946918448903713533452892811358569088505074191268688299705650025084999266583001029225421024158341352668397983576043749215378220164099717336965204871246478751736839129358821807059386935205375885294379791239125294641298199624054916468841008 (loc i) (loc k)

def state04 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 4 405 77656608612353981870884394036999095762763403001529013896564474863719831940004201507372504272052901674661403172619261146016 (loc i) (loc k)

def state05 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 5 1 0 (loc i) (loc k)

theorem covered : ∀ i : X, ∃ k : Fin 5, rep k = i := by decide +kernel

theorem baseRow00 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨0,by decide⟩) k =
      (data 10).matrix (row 10) 4 2 (rep ⟨0,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow01 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨1,by decide⟩) k =
      (data 10).matrix (row 10) 4 2 (rep ⟨1,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow02 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨2,by decide⟩) k =
      (data 10).matrix (row 10) 4 2 (rep ⟨2,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow03 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨3,by decide⟩) k =
      (data 10).matrix (row 10) 4 2 (rep ⟨3,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow04 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨4,by decide⟩) k =
      (data 10).matrix (row 10) 4 2 (rep ⟨4,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator i k =
    (data 10).matrix (row 10) 4 2 i k := by
  intro i k
  obtain ⟨v,rfl⟩ := covered i
  fin_cases v
  · exact baseRow00 k
  · exact baseRow01 k
  · exact baseRow02 k
  · exact baseRow03 k
  · exact baseRow04 k

theorem matrix_eq : (data 10).matrix (row 10) 4 2 = Bareiss.lift state00 1 denominator := by
  funext i k
  exact (base i k).symm

theorem common_explicit : Bareiss.common (Bareiss.lift state00 1 denominator) = denominator := by decide +kernel

theorem clear_explicit : Bareiss.clear (Bareiss.lift state00 1 denominator) denominator = state00 := by
  have h : ∀ i k : X, Bareiss.clear (Bareiss.lift state00 1 denominator) denominator i k = state00 i k := by decide +kernel
  exact funext fun i => funext fun k => h i k

theorem step00 : Bareiss.FiniteNext.Step state00 state01 (rep ⟨0,by decide⟩) 1 := by decide +kernel

theorem pivot00 : state00 (rep ⟨0,by decide⟩) (rep ⟨0,by decide⟩) = 12117532182078267963432414 := by decide +kernel

theorem step01 : Bareiss.FiniteNext.Step state01 state02 (rep ⟨1,by decide⟩) 12117532182078267963432414 := by decide +kernel

theorem pivot01 : state01 (rep ⟨1,by decide⟩) (rep ⟨1,by decide⟩) = 1341726310211069935561876818543053361610971989056236 := by decide +kernel

theorem step02 : Bareiss.FiniteNext.Step state02 state03 (rep ⟨2,by decide⟩) 1341726310211069935561876818543053361610971989056236 := by decide +kernel

theorem pivot02 : state02 (rep ⟨2,by decide⟩) (rep ⟨2,by decide⟩) = 18588838066068510820715346961990955821751740976996164970495718805256738976162 := by decide +kernel

theorem step03 : Bareiss.FiniteNext.Step state03 state04 (rep ⟨3,by decide⟩) 18588838066068510820715346961990955821751740976996164970495718805256738976162 := by decide +kernel

theorem pivot03 : state03 (rep ⟨3,by decide⟩) (rep ⟨3,by decide⟩) = 56023093974264430789652985262976344703159665611648116757464177166608762961912340285402897056477547800 := by decide +kernel

theorem step04 : Bareiss.FiniteNext.Step state04 state05 (rep ⟨4,by decide⟩) 56023093974264430789652985262976344703159665611648116757464177166608762961912340285402897056477547800 := by decide +kernel

theorem pivot04 : state04 (rep ⟨4,by decide⟩) (rep ⟨4,by decide⟩) = 38828304306176990935442197018499547881381701500764506948282237431859915970002100753686252136026450837330701586309630573008 := by decide +kernel

theorem run05 : Bareiss.run state05 38828304306176990935442197018499547881381701500764506948282237431859915970002100753686252136026450837330701586309630573008 [] = true := Bareiss.FiniteNext.run_nil_of_zero (by decide +kernel)

theorem run04 : Bareiss.run state04 56023093974264430789652985262976344703159665611648116757464177166608762961912340285402897056477547800 [rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step04
  simpa only [pivot04] using run05

theorem run03 : Bareiss.run state03 18588838066068510820715346961990955821751740976996164970495718805256738976162 [rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step03
  simpa only [pivot03] using run04

theorem run02 : Bareiss.run state02 1341726310211069935561876818543053361610971989056236 [rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step02
  simpa only [pivot02] using run03

theorem run01 : Bareiss.run state01 12117532182078267963432414 [rep ⟨1,by decide⟩,rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step01
  simpa only [pivot01] using run02

theorem run00 : Bareiss.run state00 1 [rep ⟨0,by decide⟩,rep ⟨1,by decide⟩,rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step00
  simpa only [pivot00] using run01

theorem pivot_order : pivots 4 2 = [rep ⟨0,by decide⟩,rep ⟨1,by decide⟩,rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] := by decide +kernel

theorem checked : cachedAt 10 4 2 = true := by
  have hc : Bareiss.common ((data 10).matrix (row 10) 4 2) = denominator := by
    rw [matrix_eq]
    exact common_explicit
  have hm : Bareiss.clear ((data 10).matrix (row 10) 4 2) denominator = state00 := by
    rw [matrix_eq]
    exact clear_explicit
  unfold cachedAt
  rw [Bareiss.cachedQ_eq,pivot_order]
  exact Bareiss.FiniteNext.checkQ_of_trace hc hm ⟨by decide +kernel,base⟩ run00

theorem good : Good 10 4 2 := by
  apply Good.of_test
  simpa only [cachedAt,Bareiss.cachedQ_eq,Squares.Data.test] using checked

end Strichartz.Free.Stability.Hermite.Finite30.Low_10_4_2

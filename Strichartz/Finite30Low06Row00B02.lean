module

public import Strichartz.Finite30Trace
import all Strichartz.Finite30Trace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact kernel certificate for row 0, bidegree (4,2). -/
namespace Strichartz.Free.Stability.Hermite.Finite30.Low_0_4_2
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
def denominator : ℕ := 9312322610461500000000000000000

def state00 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 0 108 151010570994352407526514965406648540462514307250278974986976497583283585357083801002792074013458320719751005223391350290687932636494753234596860785403646511646396581098798978259954502193525357203581061799813105883709047145251508177396895889045208557999337684883151161935312694321308133423922106739160600912485262948402114971033580366974455550674819882279735186519545651224407404782059917603576420424165939969741425428301947129372928379110299421266272656776234578437512847565813914230546 (loc i) (loc k)

def state01 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 1 205 1228201073684695760032446219305771399636294970846372236048621885283511376010990878768464639223997675105995627854068261646080423445186858110659534762193601112027305534849855964185432830001075468032194861080148141221959406350854723002193677959995872628091972654466152509349801202716501950129024973322445540827780474330484974936819509364642481780721069978228681313836537084485900746235190745834930334054491809208813732126968729534909955688032581118417971091936041057081564795524768189868896357480636133951294222602040326535777992797025202127377810795121371488090984698239246303761938091660337846621922200441093743823608 (loc i) (loc k)

def state02 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 2 306 356769278202035923492029554334301445676355141926295363117698251616717441308636576073447993761671183130061790439952999279337896880268626206752369380649632619065879761105548235857541685045741285069157245295645650680013642031752223120676880888412230233007218447072097226793517360910405299391383178415588676676134402942038998873796087784193664030236416877405754402570393612928846077621331902819701593821076544166160251382717071874575028980974367412909508897685290277456643032544747773777796441505837591291631935702323929800030896513870455450493017426225488 (loc i) (loc k)

def state03 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 3 405 35490281299279634599450615355078942674480165425330297467413939450893213127696149982948542316352859411075024517627864482724137952270571545701201791818324295153522586570259927571664032318593078250073986652221316993077523270676813234657549258336366208511275883362884487976567128504649134142614538433864938338637769005093878447880672378989706531979767353008384768736980 (loc i) (loc k)

def state04 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 4 502 10329539379651527286390390870747499009628532569948601545654958613250546281600016491321367233727811741891509439047038596923917281845579822936007876211134 (loc i) (loc k)

def state05 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 5 1 0 (loc i) (loc k)

theorem covered : ∀ i : X, ∃ k : Fin 5, rep k = i := by decide +kernel

theorem baseRow00 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨0,by decide⟩) k =
      (data 0).matrix (row 0) 4 2 (rep ⟨0,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow01 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨1,by decide⟩) k =
      (data 0).matrix (row 0) 4 2 (rep ⟨1,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow02 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨2,by decide⟩) k =
      (data 0).matrix (row 0) 4 2 (rep ⟨2,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow03 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨3,by decide⟩) k =
      (data 0).matrix (row 0) 4 2 (rep ⟨3,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow04 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨4,by decide⟩) k =
      (data 0).matrix (row 0) 4 2 (rep ⟨4,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator i k =
    (data 0).matrix (row 0) 4 2 i k := by
  intro i k
  obtain ⟨v,rfl⟩ := covered i
  fin_cases v
  · exact baseRow00 k
  · exact baseRow01 k
  · exact baseRow02 k
  · exact baseRow03 k
  · exact baseRow04 k

theorem matrix_eq : (data 0).matrix (row 0) 4 2 = Bareiss.lift state00 1 denominator := by
  funext i k
  exact (base i k).symm

theorem common_explicit : Bareiss.common (Bareiss.lift state00 1 denominator) = denominator := by decide +kernel

theorem clear_explicit : Bareiss.clear (Bareiss.lift state00 1 denominator) denominator = state00 := by
  have h : ∀ i k : X, Bareiss.clear (Bareiss.lift state00 1 denominator) denominator i k = state00 i k := by decide +kernel
  exact funext fun i => funext fun k => h i k

theorem step00 : Bareiss.FiniteNext.Step state00 state01 (rep ⟨0,by decide⟩) 1 := by decide +kernel

theorem pivot00 : state00 (rep ⟨0,by decide⟩) (rep ⟨0,by decide⟩) = 892749404790869672089530380169 := by decide +kernel

theorem step01 : Bareiss.FiniteNext.Step state01 state02 (rep ⟨1,by decide⟩) 892749404790869672089530380169 := by decide +kernel

theorem pivot01 : state01 (rep ⟨1,by decide⟩) (rep ⟨1,by decide⟩) = 17456391638513579024533163644355843506855473924686946196710780 := by decide +kernel

theorem step02 : Bareiss.FiniteNext.Step state02 state03 (rep ⟨2,by decide⟩) 17456391638513579024533163644355843506855473924686946196710780 := by decide +kernel

theorem pivot02 : state02 (rep ⟨2,by decide⟩) (rep ⟨2,by decide⟩) = 12461791652590658760838462260899020917474717581601490985614389108041736899695616669632951464 := by decide +kernel

theorem step03 : Bareiss.FiniteNext.Step state03 state04 (rep ⟨3,by decide⟩) 12461791652590658760838462260899020917474717581601490985614389108041736899695616669632951464 := by decide +kernel

theorem pivot03 : state03 (rep ⟨3,by decide⟩) (rep ⟨3,by decide⟩) = 28004968551039713238296787341257455159344554660553428100601898741546462374022460676143576364984359399512544142634706141034 := by decide +kernel

theorem step04 : Bareiss.FiniteNext.Step state04 state05 (rep ⟨4,by decide⟩) 28004968551039713238296787341257455159344554660553428100601898741546462374022460676143576364984359399512544142634706141034 := by decide +kernel

theorem pivot04 : state04 (rep ⟨4,by decide⟩) (rep ⟨4,by decide⟩) = 5164769689825763643195195435373749504814266284974300772827479306625273140800008245660683616863905870945754719523519298461958640922789911468003938105567 := by decide +kernel

theorem run05 : Bareiss.run state05 5164769689825763643195195435373749504814266284974300772827479306625273140800008245660683616863905870945754719523519298461958640922789911468003938105567 [] = true := Bareiss.FiniteNext.run_nil_of_zero (by decide +kernel)

theorem run04 : Bareiss.run state04 28004968551039713238296787341257455159344554660553428100601898741546462374022460676143576364984359399512544142634706141034 [rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step04
  simpa only [pivot04] using run05

theorem run03 : Bareiss.run state03 12461791652590658760838462260899020917474717581601490985614389108041736899695616669632951464 [rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step03
  simpa only [pivot03] using run04

theorem run02 : Bareiss.run state02 17456391638513579024533163644355843506855473924686946196710780 [rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step02
  simpa only [pivot02] using run03

theorem run01 : Bareiss.run state01 892749404790869672089530380169 [rep ⟨1,by decide⟩,rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step01
  simpa only [pivot01] using run02

theorem run00 : Bareiss.run state00 1 [rep ⟨0,by decide⟩,rep ⟨1,by decide⟩,rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] = true := by
  apply Bareiss.FiniteNext.run_cons_of_step step00
  simpa only [pivot00] using run01

theorem pivot_order : pivots 4 2 = [rep ⟨0,by decide⟩,rep ⟨1,by decide⟩,rep ⟨2,by decide⟩,rep ⟨3,by decide⟩,rep ⟨4,by decide⟩] := by decide +kernel

theorem checked : cachedAt 0 4 2 = true := by
  have hc : Bareiss.common ((data 0).matrix (row 0) 4 2) = denominator := by
    rw [matrix_eq]
    exact common_explicit
  have hm : Bareiss.clear ((data 0).matrix (row 0) 4 2) denominator = state00 := by
    rw [matrix_eq]
    exact clear_explicit
  unfold cachedAt
  rw [Bareiss.cachedQ_eq,pivot_order]
  exact Bareiss.FiniteNext.checkQ_of_trace hc hm ⟨by decide +kernel,base⟩ run00

theorem good : Good 0 4 2 := by
  apply Good.of_test
  simpa only [cachedAt,Bareiss.cachedQ_eq,Squares.Data.test] using checked

end Strichartz.Free.Stability.Hermite.Finite30.Low_0_4_2

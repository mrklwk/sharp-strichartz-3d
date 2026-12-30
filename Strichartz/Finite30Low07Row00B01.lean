module

public import Strichartz.Finite30TraceBatch
import all Strichartz.Finite30TraceBatch

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact kernel certificate for row 0, bidegree (6,1). -/
namespace Strichartz.Free.Stability.Hermite.Finite30.Low_0_6_1
open Gauss Squares
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000
set_option Elab.async false
abbrev X := Representatives 6 1
def ordering : List Index := [(0, 0), (2, 0), (2, 1), (3, 0)]
def rep (k : Fin 4) : X := ⟨ordering.getD k.val (0,0), by
  have h : ∀ k : Fin 4, ordering.getD k.val (0,0) ∈ reps 6 1 := by decide +kernel
  exact h k⟩
def loc (i : X) : ℕ := ordering.idxOf i.val
def denominator : ℕ := 99080964500000000000000000

def state00 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 0 94 223420238627348190844946525055721854219912865198702788257525896455083335057231235332897014159744109375052687125744718599498950323868212271579284309908218855938983752482347413611484570800449674797769177630979074207842699988450217952834872584056814504174693330809738371394757242653996 (loc i) (loc k)

def state01 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 1 180 11373767264449433437524199002537304027531734882428608396507317839509979325987487491540243199034129956831080078313891201626641568727992169625361617802058892816818259392244458521270567154314098917660744655169762974591440724988890105056665832920332674540145206894757635663924178984486464512751775979733960472337757932434045981164 (loc i) (loc k)

def state02 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 2 267 6934019117078706391713781159009916580319556836080457720708027827888622231858504563712940969694657218689275016513183119160757272868899688944811274368415201339246879555151728760232018076335736376548398438854488590893337483881781853417405112960 (loc i) (loc k)

def state03 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 3 347 264673160099959468762983764461205361778953911053157276530969728168502234882990762868143888726207545680372 (loc i) (loc k)

def state04 : Bareiss.ZMat X := fun i k => Bareiss.Finite30.unpack 4 1 0 (loc i) (loc k)

theorem covered : ∀ i : X, ∃ k : Fin 4, rep k = i := by decide +kernel

theorem baseRow00 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨0,by decide⟩) k =
      (data 0).matrix (row 0) 6 1 (rep ⟨0,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow01 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨1,by decide⟩) k =
      (data 0).matrix (row 0) 6 1 (rep ⟨1,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow02 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨2,by decide⟩) k =
      (data 0).matrix (row 0) 6 1 (rep ⟨2,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem baseRow03 : ∀ k : X,
    Bareiss.lift state00 1 denominator (rep ⟨3,by decide⟩) k =
      (data 0).matrix (row 0) 6 1 (rep ⟨3,by decide⟩) k := by
  rw [←FiniteNext.guardedMatrix_eq]
  decide +kernel

theorem base : ∀ i k : X, Bareiss.lift state00 1 denominator i k =
    (data 0).matrix (row 0) 6 1 i k := by
  intro i k
  obtain ⟨v,rfl⟩ := covered i
  fin_cases v
  · exact baseRow00 k
  · exact baseRow01 k
  · exact baseRow02 k
  · exact baseRow03 k

theorem matrix_eq : (data 0).matrix (row 0) 6 1 = Bareiss.lift state00 1 denominator := by
  funext i k
  exact (base i k).symm

theorem common_explicit : Bareiss.common (Bareiss.lift state00 1 denominator) = denominator := by decide +kernel

theorem clear_explicit : Bareiss.clear (Bareiss.lift state00 1 denominator) denominator = state00 := by
  have h : ∀ i k : X, Bareiss.clear (Bareiss.lift state00 1 denominator) denominator i k = state00 i k := by decide +kernel
  exact funext fun i => funext fun k => h i k

theorem run00 : Bareiss.run state00 1 [rep ⟨0,by decide⟩,rep ⟨1,by decide⟩,rep ⟨2,by decide⟩,rep ⟨3,by decide⟩] = true := by
  apply Bareiss.Finite30.run_of_trace (ms := [state01,state02,state03,state04])
  decide +kernel

theorem pivot_order : pivots 6 1 = [rep ⟨0,by decide⟩,rep ⟨1,by decide⟩,rep ⟨2,by decide⟩,rep ⟨3,by decide⟩] := by decide +kernel

theorem checked : cachedAt 0 6 1 = true := by
  have hc : Bareiss.common ((data 0).matrix (row 0) 6 1) = denominator := by
    rw [matrix_eq]
    exact common_explicit
  have hm : Bareiss.clear ((data 0).matrix (row 0) 6 1) denominator = state00 := by
    rw [matrix_eq]
    exact clear_explicit
  unfold cachedAt
  rw [Bareiss.cachedQ_eq,pivot_order]
  exact Bareiss.FiniteNext.checkQ_of_trace hc hm ⟨by decide +kernel,base⟩ run00

theorem good : Good 0 6 1 := by
  apply Good.of_test
  simpa only [cachedAt,Bareiss.cachedQ_eq,Squares.Data.test] using checked

end Strichartz.Free.Stability.Hermite.Finite30.Low_0_6_1

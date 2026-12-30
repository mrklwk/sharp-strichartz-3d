module

public import Strichartz.SignPlanePhysical
import all Strichartz.SignPlanePhysical

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Grouping planar and difference energies into equal-frequency blocks.
The grouping is over the full countably infinite basis. -/
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Signed
open Projection.Schur ProductL2

variable {p : PlaneH} {v : LineH} {a : ℂ}

structure Hermites (ha : 0 < a.re) where
  h : ℕ → LineH
  head : h 0 = Line.Fock.unitPacket ha 0
  tight : ∀ w : LineH, HasSum (fun i => ‖⟪w,h i⟫_ℂ‖^2) (‖w‖^2)
  even : ∀ u v : LineH, HasSum (fun k : ℕ × ℕ =>
    ‖⟪Line.Fock.beam (tensor u v),tensor (h k.2) (h (2*k.1))⟫_ℂ‖^2)
    (‖evenPart u v‖^2)

namespace Hermites
variable {ha : 0 < a.re} (e : Frame p v) (b : Hermites ha) (G : H)

abbrev Index := ℕ × ℕ × Fin 2 × ℕ

def block (t : Index) : Block where
  n := t.1
  l := t.2.1
  sign := t.2.2.1
  a i := (-1:ℂ)^(t.1-i) *
    ⟪Line.Fock.beam (tensor (project (e.mode (i,t.2.1,t.2.2.1)) G) v),
      tensor (b.h t.2.2.2) (b.h (2*(t.1-i)))⟫_ℂ

def place (d : Mode) (k : ℕ × ℕ) : Index :=
  (d.1+k.1,d.2.1,d.2.2,k.2)

theorem place_injective (d : Mode) : Function.Injective (place d) := by
  rintro ⟨k,s⟩ ⟨k',s'⟩ h
  simp [place] at h
  exact Prod.ext h.1 h.2

theorem slot_place (d : Mode) (k : ℕ × ℕ) :
    (b.block e G (place d k)).slot d =
      ‖⟪Line.Fock.beam (tensor (project (e.mode d) G) v),
        tensor (b.h k.2) (b.h (2*k.1))⟫_ℂ‖^2 := by
  rcases d with ⟨i,l,r⟩
  rw [Block.slot,sum_eq_single_of_mem i (by simp [block,place])]
  · simp [block,place]
  · intro j _ hj
    simp [block,place,hj]

theorem slot_outside (d : Mode) (t : Index) (ht : t ∉ Set.range (place d)) :
    (b.block e G t).slot d = 0 := by
  rcases t with ⟨n,l,r,s⟩
  refine sum_eq_zero fun i hi => ?_
  change i ∈ range (n+1) at hi
  rw [mem_range] at hi
  refine if_neg ?_
  intro he
  change (i,l,r) = d at he
  subst d
  exact ht ⟨(n-i,s),by simp [place,Nat.add_sub_of_le (Nat.le_of_lt_succ hi)]⟩

theorem difference (d : Mode) : HasSum (fun i => (b.block e G i).slot d)
    (‖evenPart (project (e.mode d) G) v‖^2) := by
  apply ((place_injective d).hasSum_iff (f := fun i => (b.block e G i).slot d)
    (b.slot_outside e G d)).mp
  exact (b.even _ _).congr_fun fun k => b.slot_place e G d k

def bottom (s : ℕ) : Index := (0,0,0,s)

theorem bottom_injective : Function.Injective bottom :=
  fun _ _ h => congrArg (fun t : Index => t.2.2.2) h

theorem bottom_place (s : ℕ) : (b.block e G (bottom s)).zero =
    ‖⟪Row.B (Line.Fock.beam (tensor (project p G) v)) (Line.Fock.unitPacket ha 0),
      b.h s⟫_ℂ‖^2 := by
  rw [Row.inner_B]
  simp [Block.zero,block,bottom,b.head,e.head]

theorem bottom_outside (t : Index) (ht : t ∉ Set.range bottom) :
    (b.block e G t).zero = 0 := by
  rcases t with ⟨n,l,r,s⟩
  by_cases hn : n+l = 0
  · have h₁ : n = 0 := by omega
    have h₂ : l = 0 := by omega
    subst n l
    have hr : r ≠ 0 := fun he => ht ⟨s,by rw [he];rfl⟩
    have hr' : r = 1 := by omega
    rw [hr']
    have he : tensor (0 : LineH) v = 0 := norm_eq_zero.mp (by rw [norm_tensor,norm_zero,zero_mul])
    simp [Block.zero,block,e.vacant,project_zero,he]
  · exact if_neg hn

theorem base : HasSum (fun i => (b.block e G i).zero)
    (‖Row.B (Line.Fock.beam (tensor (project p G) v)) (Line.Fock.unitPacket ha 0)‖^2) := by
  apply (bottom_injective.hasSum_iff (f := fun i => (b.block e G i).zero)
    (b.bottom_outside e G)).mp
  exact (b.tight _).congr_fun fun i => b.bottom_place e G i

end Hermites
end Strichartz.Free.Gauss.Signed

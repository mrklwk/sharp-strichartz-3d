module

public import Strichartz.BasisBeam
import all Strichartz.BasisBeam
public import Strichartz.BasisOrtho
import all Strichartz.BasisOrtho
public import Strichartz.BasisLimit
import all Strichartz.BasisLimit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact supports for finite inputs. Both inputs have line degree at
most N. The plane input has radial index plus angular frequency at most N.
The sum and difference transformation conserves total line degree. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology InnerProductSpace
namespace Strichartz.Free.Gauss.Signed
open Projection.Schur ProductL2 Line.Fock

def modeBox (N : ℕ) : Finset Mode :=
  range (N+1) ×ˢ range (N+1) ×ˢ univ

def blockBox (N : ℕ) : Finset Hermites.Index :=
  range (2*N+1) ×ˢ range (N+1) ×ˢ univ ×ˢ range (2*N+1)

theorem eventually_span {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type} {e : ι → E} (D : ι → ℕ) {x : E} (hx : x ∈ finiteSpan e) :
    ∀ᶠ N in atTop, x ∈ Submodule.span ℂ (e '' {i | D i ≤ N}) := by
  unfold finiteSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    filter_upwards [eventually_ge_atTop (D i)] with N hN
    exact Submodule.subset_span ⟨i,hN,rfl⟩
  | zero => exact .of_forall fun _ => Submodule.zero_mem _
  | add x y _ _ hx hy =>
    filter_upwards [hx,hy] with _ h k using Submodule.add_mem _ h k
  | smul c x _ hx =>
    filter_upwards [hx] with _ h using Submodule.smul_mem _ c h

namespace Coordinates
variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)
    {N : ℕ} {v : LineH} {G : H}

def lineSpan (ha : 0 < a.re) (N : ℕ) :=
  Submodule.span ℂ ((Basis.h ha) '' Set.Iic N)

def spaceSpan (N : ℕ) :=
  Submodule.span ℂ (w.productModes '' {k | k.1.1 + k.1.2.1 ≤ N ∧ k.2 ≤ N})

theorem common_cutoff (hv : v ∈ finiteSpan (Basis.h hp.2.1))
    (hG : G ∈ finiteSpan w.productModes) :
    ∀ᶠ N in atTop, v ∈ lineSpan hp.2.1 N ∧ G ∈ w.spaceSpan N := by
  filter_upwards [eventually_span id hv,
    eventually_span (fun k : Mode × ℕ => max (k.1.1+k.1.2.1) k.2) hG] with N hn hm
  exact ⟨hn,by simpa only [spaceSpan,max_le_iff] using hm⟩

theorem projection_cutoff (hG : G ∈ w.spaceSpan N) (i : Mode) :
    (N < i.1+i.2.1 → project (w.modes i) G = 0) ∧ project (w.modes i) G ∈ lineSpan hp.2.1 N :=
  Angular.support_at (e := w.modes) (h := Basis.h hp.2.1)
    (Angular.orthogonal hp.2.1 w.c w.d w.norm) hG i

def block (v : LineH) (G : H) : Hermites.Index → Block :=
  (Basis.hermites hp.2.1).block (w.frame v) G

theorem block_cutoff (hv : v ∈ lineSpan hp.2.1 N) (hG : G ∈ w.spaceSpan N)
    (t : Hermites.Index) (ht : t ∉ blockBox N) (i : ℕ) (hi : i ≤ t.1) :
    (w.block v G t).a i = 0 := by
  simp only [blockBox,mem_product,mem_range,mem_univ,true_and] at ht
  let d : Mode := (i,t.2.1,t.2.2.1)
  change (-1:ℂ)^(t.1-i) * ⟪beam (tensor (project (w.modes d) G) v),
    tensor (Basis.h hp.2.1 t.2.2.2) (Basis.h hp.2.1 (2*(t.1-i)))⟫_ℂ = 0
  obtain ⟨hs,hu⟩ := w.projection_cutoff hG d
  by_cases he : N < i+t.2.1
  · rw [hs he,← Row.col_apply,map_zero,map_zero,inner_zero_left,mul_zero]
  · rw [Basis.beam_cutoff hp.2.1 hu hv _ _ (by omega),mul_zero]


def diagonalSum (N : ℕ) (G : H) :=
  ∑ d ∈ modeBox N, entry y d.2.1 d.1 d.1 * ‖project (w.modes d) G‖^2

def weightedSum (N : ℕ) (v : LineH) (G : H) :=
  ∑ t ∈ blockBox N, form t.1 t.2.1 (w.block v G t).a

theorem diagonal_sum (hG : G ∈ w.spaceSpan N) :
    HasSum (fun d => Planar.diagonal d.2.1 d.1 * ‖project (w.modes d) G‖^2)
      (w.diagonalSum N G) := by
  simp only [Planar.diagonal_eq,diagonalSum]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  simp only [modeBox,mem_product,mem_range,mem_univ,and_true] at hi
  rw [(w.projection_cutoff hG i).1 (by omega),norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]

theorem weighted_sum (hv : v ∈ lineSpan hp.2.1 N) (hG : G ∈ w.spaceSpan N) :
    HasSum (fun t => ∫ x, ‖Planar.radial (w.block v G t) x‖^2 ∂Planar.law)
      (w.weightedSum N v G) := by
  simp only [Planar.radial_form]
  change HasSum (fun t : Hermites.Index => form t.1 t.2.1 (w.block v G t).a)
    (w.weightedSum N v G)
  apply hasSum_sum_of_ne_finset_zero
  intro t ht
  refine sum_eq_zero fun i hi => ?_
  have h := w.block_cutoff hv hG t ht i (Nat.le_of_lt_succ (mem_range.mp hi))
  simp [h]

end Coordinates
end Strichartz.Free.Gauss.Signed

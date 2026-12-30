module

public import Strichartz.OrbitAction
import all Strichartz.OrbitAction
public import Strichartz.BasisIntegrals
import all Strichartz.BasisIntegrals

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Equality on coherent plane packets tensored with arbitrary line
functions determines a bounded Hermitian form on the full space. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed
open ProductL2

structure Form where
  val : H → H → ℂ
  swap : ∀ f g, conj (val f g) = val g f
  add : ∀ f g h, val f (g+h) = val f g + val f h
  smul : ∀ f g (c : ℂ), val f (c • g) = c * val f g
  bound : ∀ f, ∃ C : ℝ, ∀ g, ‖g‖ = 1 → ‖val f g‖ ≤ C

theorem Form.rep (A : Form) (f : H) : ∃ x : H, ∀ g, A.val f g = ⟪x,g⟫_ℂ := by
  let L : H →ₗ[ℂ] ℂ := {
    toFun := A.val f
    map_add' := A.add f
    map_smul' := fun c g => A.smul f g c }
  obtain ⟨C,hC⟩ := A.bound f
  have hb (g : H) : ‖L g‖ ≤ C*‖g‖ := by
    by_cases h : g = 0
    · simp [h]
    have hp : 0 < ‖g‖ := norm_pos_iff.mpr h
    have ht := hC ((↑‖g‖:ℂ)⁻¹ • g) (by
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
        inv_mul_cancel₀ hp.ne'])
    rw [A.smul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      inv_mul_le_iff₀ hp] at ht
    exact ht.trans_eq (mul_comm _ _)
  obtain ⟨x,hx⟩ := (InnerProductSpace.toDual ℂ H).surjective (L.mkContinuous C hb)
  exact ⟨x,fun g => (DFunLike.congr_fun hx g).symm⟩

namespace Coordinates
variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

theorem product_total (f : H)
    (h : ∀ x y v, ⟪f,separatedInput (w.pulse x y) v⟫_ℂ = 0) : f = 0 := by
  obtain ⟨u,rfl⟩ := joinL2.surjective f
  suffices u = 0 by rw [this,map_zero]
  refine total_products (fun z : ℂ × ℂ => w.pulse z.1 z.2) (fun v : LineH => v)
    (fun g hg => w.pulse_total g (fun x y => hg (x,y)))
    (fun v hv => inner_self_eq_zero.mp (hv v)) u ?_
  rintro ⟨x,y⟩ v
  simpa only [separatedInput,joinL2.inner_map_map] using h x y v

theorem form_ext (A B : Form) (h : ∀ x y u v f g,
    A.val (separatedInput (w.pulse x y) f) (separatedInput (w.pulse u v) g) =
    B.val (separatedInput (w.pulse x y) f) (separatedInput (w.pulse u v) g)) (f g : H) :
    A.val f g = B.val f g := by
  have he (s : H) (ht : ∀ x y v, A.val s (separatedInput (w.pulse x y) v) =
      B.val s (separatedInput (w.pulse x y) v)) (t : H) : A.val s t = B.val s t := by
    obtain ⟨i,hi⟩ := A.rep s
    obtain ⟨j,hj⟩ := B.rep s
    have hh := w.product_total (i-j) (fun x y v => by
      rw [inner_sub_left,← hi,← hj,ht,sub_self])
    rw [hi,hj,sub_eq_zero.mp hh]
  refine he f (fun x y v => ?_) g
  rw [← A.swap,← B.swap,he _ (fun u z t => h x y u z v t)]

end Coordinates
end Strichartz.Free.Gauss.Signed

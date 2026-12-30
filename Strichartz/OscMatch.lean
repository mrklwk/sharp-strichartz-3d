module

public import Strichartz.OscSplit
import all Strichartz.OscSplit

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The scalar remaining after the spatial integration, including
the slots which are identically zero at angular degree zero. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates
open Line.Fock.Basis OscTime Projection.Schur Lens

def amplitude (a : ℂ) (D : Hermites.Index → Block) (t : ℝ) (T : Hermites.Index) (i : ℕ) :=
  conj ((D T).a i) * ρ a t ^ (T.1-i) * (↑√(b (T.1-i)):ℂ)

def pref (a : ℂ) (D : Hermites.Index → Block) (t : ℝ) (T S : Hermites.Index) (i j : ℕ) :=
  (μ a t:ℂ) * ↑√2 * conj (amplitude a D t T i) * amplitude a D t S j

variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

theorem block_empty (v : LineH) (G : H) (T : Hermites.Index) (i : ℕ)
    (he : T.2.1=0 ∧ T.2.2.1=1) : (w.block v G T).a i = 0 := by
  have hm : w.modes (i,T.2.1,T.2.2.1) = 0 := by simp [modes,Angular.mode,he.1,he.2]
  change (-1:ℂ)^(T.1-i) * ⟪Line.Fock.beam (ProductL2.tensor
    (project (w.modes (i,T.2.1,T.2.2.1)) G) v), _⟫_ℂ = 0
  rw [hm,project_zero,← Row.col_apply,map_zero,map_zero,inner_zero_left,mul_zero]

set_option maxHeartbeats 460000 in
theorem spatial_match (v : LineH) (G : H) (t : ℝ) (T S : Hermites.Index)
    (i j : ℕ) (hi : i ≤ T.1) (hj : j ≤ S.1) :
    pref a (w.block v G) t T S i j * (∫ z, w.spacePair t T S i j z) =
      mixedEntry a (w.block v G) T S i j t := by
  by_cases ht : T.2.1=0 ∧ T.2.2.1=1
  · simp [pref,amplitude,w.block_empty v G T i ht,mixedEntry]
  by_cases hs : S.2.1=0 ∧ S.2.2.1=1
  · simp [pref,amplitude,w.block_empty v G S j hs,mixedEntry]
  rw [(w.space_gram t T S i j).2,vector,vector,w.planar_mode t _ _ _ _ _ _ ht hs,mixedEntry]
  by_cases he : T.2 = S.2
  · simp only [if_pos he,if_pos (show T.2.1=S.2.1 ∧ T.2.2.1=S.2.2.1 by rw [he]; simp),
      if_pos (show T.2.2.2=S.2.2.2 by rw [he])]
    have h₂ : (↑√2:ℂ) ≠ 0 := by exact_mod_cast (show √2 ≠ 0 by positivity)
    rw [pref,amplitude,amplitude,sqrt_mul (b_pos _).le,Complex.ofReal_mul,Complex.ofReal_mul]
    simp only [map_mul,map_pow,starRingEnd_self_apply,Complex.conj_ofReal]
    have hp₁ : conj (ρ a t)^T.1 = conj (ρ a t)^(T.1-i)*conj (ρ a t)^i := by
      rw [← pow_add,Nat.sub_add_cancel hi]
    have hp₂ : ρ a t^S.1 = ρ a t^(S.1-j)*ρ a t^j := by rw [← pow_add,Nat.sub_add_cancel hj]
    rw [hp₁,hp₂]
    conv_rhs => rw [← mul_one (_ * _),← mul_inv_cancel₀ h₂]
    ring
  · rw [if_neg he]
    split_ifs with h k
    · exact (he (Prod.ext h.1 (Prod.ext h.2 k))).elim
    all_goals simp

end Strichartz.Free.Gauss.Signed.Coordinates

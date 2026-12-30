module

public import Strichartz.FreeGroup
import all Strichartz.FreeGroup

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Orthonormal center and displacement coordinates for pairs and triples -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Polar

def pairFrame (p : Plane₂ × Plane₂) : Plane₂ × Plane₂ :=
  ((√2/2) • (p.1+p.2), (√2/2) • (p.1-p.2))

theorem pairFrame_norm (p : Plane₂ × Plane₂) :
    ‖(pairFrame p).1‖^2 + ‖(pairFrame p).2‖^2 = ‖p.1‖^2 + ‖p.2‖^2 := by
  have hs : ‖√2 / (2:ℝ)‖^2 = (1:ℝ)/2 := by
    rw [Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [pairFrame,norm_smul,mul_pow,hs]
  rw [norm_add_sq_real,norm_sub_sq_real]
  ring

def pairFrameLin : WithLp 2 (Plane₂ × Plane₂) →ₗᵢ[ℝ] WithLp 2 (Plane₂ × Plane₂) where
  toFun p := WithLp.toLp 2 (pairFrame p.ofLp)
  map_add' p q := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [pairFrame,smul_add,smul_sub] <;> abel
  map_smul' c p := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [pairFrame,smul_add,smul_sub,smul_comm (√2 / (2:ℝ)) c]
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 p]
    exact pairFrame_norm _

theorem pairFrame_preserving : MeasurePreserving pairFrame volume volume :=
  (WithLp.volume_preserving_ofLp Plane₂ Plane₂).comp
    ((pairFrameLin.toLinearIsometryEquiv rfl).measurePreserving.comp
      (WithLp.volume_preserving_toLp Plane₂ Plane₂))

def tripleFrame (p : ℝ × ℝ × ℝ) : ℝ × Plane₂ :=
  let a : ℝ := √3/3
  (a*(p.1+p.2.1+p.2.2),WithLp.toLp 2
    (a*p.1+(1-a)/2*p.2.1-(1+a)/2*p.2.2,
     a*p.1-(1+a)/2*p.2.1+(1-a)/2*p.2.2))

theorem tripleFrame_norm (p : ℝ × ℝ × ℝ) :
    ‖(tripleFrame p).1‖^2 + ‖(tripleFrame p).2‖^2 =
      ‖p.1‖^2 + (‖p.2.1‖^2 + ‖p.2.2‖^2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [tripleFrame,WithLp.toLp_fst,WithLp.toLp_snd,Real.norm_eq_abs,sq_abs]
  have h : (√3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [h]
  ring

def tripleFrameLin : WithLp 2 (ℝ × Plane₂) →ₗᵢ[ℝ] WithLp 2 (ℝ × Plane₂) where
  toFun p := WithLp.toLp 2 (tripleFrame (p.fst,p.snd.ofLp))
  map_add' p q := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp [tripleFrame]; ring
    · apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp [tripleFrame] <;> ring
  map_smul' c p := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp [tripleFrame]; ring
    · apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp [tripleFrame] <;> ring
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 p,
      WithLp.prod_norm_sq_eq_of_L2 p.snd]
    exact tripleFrame_norm (p.fst,p.snd.ofLp)

theorem tripleFrame_preserving : MeasurePreserving tripleFrame volume volume :=
  (WithLp.volume_preserving_ofLp ℝ Plane₂).comp
    ((tripleFrameLin.toLinearIsometryEquiv rfl).measurePreserving.comp
      ((WithLp.volume_preserving_toLp ℝ Plane₂).comp
        ((MeasurePreserving.id (volume : Measure ℝ)).prod
          (WithLp.volume_preserving_toLp ℝ ℝ))))

end Strichartz.Free.Polar

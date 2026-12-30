module

public import Strichartz.PolarDensity
import all Strichartz.PolarDensity
public import Strichartz.PolarFrames
import all Strichartz.PolarFrames
public import Strichartz.UniqueMomentum
import all Strichartz.UniqueMomentum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Pushforward laws for the two and three particle collision coordinates -/
noncomputable section
open MeasureTheory Real Set Module
namespace Strichartz.Free.Polar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def mark (a : ℝ) (p : E × Plane₂) : Spacetime E := push a (p.1,‖p.2‖^2)

theorem mark_preserving {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (mark a : E × Plane₂ → _) volume
      (ENNReal.ofReal (1/(2*a^finrank ℝ E)) • volume.restrict (domain E a)) :=
  (push_energy (E := E) ha).comp ((MeasurePreserving.id volume).prod radial_preserving)

theorem pair_mark (p : Plane₂ × Plane₂) :
    pairMomentum p = mark √2 (pairFrame p) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change p.1+p.2 = (√2:ℝ) • ((√2/2:ℝ) • (p.1+p.2))
    rw [smul_smul,← mul_div_assoc,← sq,Real.sq_sqrt (by norm_num),
      div_self (by norm_num : (2:ℝ) ≠ 0),one_smul]
  · change -2*π*‖p.1‖^2 + -2*π*‖p.2‖^2 =
      -2*π*(‖(pairFrame p).1‖^2 + ‖(pairFrame p).2‖^2)
    rw [pairFrame_norm,mul_add]

theorem triple_mark (p : ℝ × ℝ × ℝ) :
    tripleMomentum p = mark √3 (tripleFrame p) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change p.1+(p.2.1+p.2.2) = (√3:ℝ) * ((√3/3)*(p.1+p.2.1+p.2.2))
    rw [← mul_assoc,← mul_div_assoc,← sq,Real.sq_sqrt (by norm_num),
      div_self (by norm_num : (3:ℝ) ≠ 0),one_mul,add_assoc]
  · change -2*π*‖p.1‖^2 + (-2*π*‖p.2.1‖^2 + -2*π*‖p.2.2‖^2) =
      -2*π*(‖(tripleFrame p).1‖^2 + ‖(tripleFrame p).2‖^2)
    rw [tripleFrame_norm,mul_add,mul_add]

theorem pair_preserving :
    MeasurePreserving (pairMomentum (E := Plane₂)) volume
      (ENNReal.ofReal (1/4) • volume.restrict (domain Plane₂ √2)) := by
  have hd : finrank ℝ Plane₂ = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq,finrank_prod,finrank_self]
  have h := (mark_preserving (E := Plane₂) (by positivity : 0 < √2)).comp pairFrame_preserving
  rw [hd,Real.sq_sqrt (by norm_num),show (2:ℝ)*2 = 4 by norm_num] at h
  exact h.congr continuous_pairMomentum.measurable (ae_of_all _ fun p => (pair_mark p).symm)

theorem triple_preserving :
    MeasurePreserving (tripleMomentum (E := ℝ)) volume
      (ENNReal.ofReal (1/(2*√3)) • volume.restrict (domain ℝ √3)) := by
  have h := (mark_preserving (E := ℝ) (by positivity : 0 < √3)).comp tripleFrame_preserving
  rw [finrank_self,pow_one] at h
  exact h.congr continuous_tripleMomentum.measurable (ae_of_all _ fun p => (triple_mark p).symm)

end Strichartz.Free.Polar

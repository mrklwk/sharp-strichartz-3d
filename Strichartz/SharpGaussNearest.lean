module

public import Strichartz.SharpGaussBoxes
import all Strichartz.SharpGaussBoxes
public import Strichartz.SharpGaussBuild
import all Strichartz.SharpGaussBuild

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Existence of a closest normalized Gaussian

A positive level of the overlap lies in a compact parameter set. No
compactness of the free Strichartz maximizing sequence is used here.
-/
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss

theorem nearest {f g₀ : H} (hg₀ : Gaussian g₀) (h₀ : 0 < ‖⟪f,g₀⟫_ℂ‖) :
    ∃ g : H, Gaussian g ∧ ∀ h : H, Gaussian h → ‖⟪f,h⟫_ℂ‖ ≤ ‖⟪f,g⟫_ℂ‖ := by
  obtain ⟨M,P,Q,hM,hb⟩ := boxes f h₀
  let S : Set Params := Icc (1/M) M ×ˢ Icc (-M) M ×ˢ Metric.closedBall 0 P ×ˢ
    Metric.closedBall 0 Q ×ˢ Metric.sphere 0 1
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))))
  have hs : S ⊆ {z : Params | 0 < z.1 ∧ ‖z.2.2.2.2‖ = 1} := by
    intro z hz
    exact ⟨lt_of_lt_of_le (by positivity : 0 < 1/M) hz.1.1,
      by simpa only [Metric.mem_sphere,dist_zero_right] using hz.2.2.2.2⟩
  have hmem (g : H) (hg : Gaussian g) (hi : ‖⟪f,g₀⟫_ℂ‖ ≤ ‖⟪f,g⟫_ℂ‖) :
      ∃ z ∈ S, build z = g := by
    obtain ⟨a,b,p,q,c,ha,hu,he⟩ := hg
    have eq : wave ha b p q c = g := Lp.ext ((wave_ae ha b p q c).trans he.symm)
    rw [← eq] at hi
    obtain ⟨hl,hr,ht,hp,hq⟩ := hb a b p q c ha hu hi
    refine ⟨(a,b,p,q,c),⟨⟨hl,hr⟩,abs_le.mp ht,?_,?_,?_⟩,?_⟩
    · simpa using hp
    · simpa using hq
    · simpa using hu
    · simpa only [build,dif_pos ha] using eq
  obtain ⟨z₀,hz₀,he₀⟩ := hmem g₀ hg₀ le_rfl
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn ⟨z₀,hz₀⟩
    (f := fun z => ‖⟪f,build z⟫_ℂ‖)
    ((continuousOn_const.inner (continuous_build.mono hs)).norm)
  obtain ⟨hp,hu⟩ := hs hz
  refine ⟨build z,?_,?_⟩
  · rw [build,dif_pos hp]
    exact wave_gaussian hp _ _ _ hu
  intro h hh
  rcases le_total ‖⟪f,g₀⟫_ℂ‖ ‖⟪f,h⟫_ℂ‖ with hi|hi
  · obtain ⟨w,hw,rfl⟩ := hmem h hh hi
    exact hm hw
  · apply hi.trans
    rw [← he₀]
    exact hm hz₀

theorem phase_shift {g : H} (hg : Gaussian g) {w : ℂ} (hw : ‖w‖ = 1) :
    Gaussian (w • g) := by
  obtain ⟨a,b,p,q,c,ha,hc,he⟩ := hg
  refine ⟨a,b,p,q,w*c,ha,by rw [norm_mul,hw,hc,one_mul],?_⟩
  filter_upwards [Lp.coeFn_smul w g,he] with x hx hx'
  rw [hx,Pi.smul_apply,smul_eq_mul,hx',move,move]
  ring

theorem align {g f : H} (hg : Gaussian g) (hh : 0 < ‖⟪f,g⟫_ℂ‖) :
    ∃ h, Gaussian h ∧ ⟪f,h⟫_ℂ = (↑‖⟪f,g⟫_ℂ‖ : ℂ) := by
  let z := ⟪f,g⟫_ℂ
  let w : ℂ := ↑‖z‖ / z
  have hz : z ≠ 0 := norm_pos_iff.mp hh
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self hh.ne']
  refine ⟨w • g,phase_shift hg hw,?_⟩
  rw [inner_smul_right]
  exact div_mul_cancel₀ _ hz

end Strichartz.Free.Gauss

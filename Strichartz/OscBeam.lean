module

public import Strichartz.OscBeamExpand
import all Strichartz.OscBeamExpand

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Restriction of a propagated finite expansion to the diagonal. The
identity in two variables first holds almost everywhere. Passing to
continuous representatives before setting the difference coordinate
equal to zero avoids restricting an L² equality to a null set. -/
noncomputable section
open MeasureTheory Filter Finset Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates
open ProductL2 Line.Fock

private theorem sum_representative (f : ℕ → Row.K) (g : ℕ → ℝ × ℝ → ℂ)
    (h : ∀ i, ∀ᵐ x ∂pairs, f i x = g i x) (M : ℕ) :
    ∀ᵐ x ∂pairs, (∑ i ∈ range M, f i) x = ∑ i ∈ range M, g i x := by
  induction M with
  | zero =>
    simp only [range_zero,sum_empty]
    exact Lp.coeFn_zero ℂ 2 pairs
  | succ M ih =>
    filter_upwards [ih,h M,Lp.coeFn_add (∑ i ∈ range M, f i) (f M)] with x h₁ h₂ h₃
    rw [sum_range_succ,sum_range_succ,h₃,Pi.add_apply,h₁,h₂]

private theorem even_terms (f : ℕ → ℂ) (hz : ∀ j, f (2*j+1) = 0) (N : ℕ) :
    (∑ l ∈ range (2*N+1), f l) = ∑ j ∈ range (N+1), f (2*j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*N.succ = 2*N+1+1 by omega,sum_range_succ,sum_range_succ f (2*N+1),
      hz,add_zero,ih,sum_range_succ (fun j => f (2*j)) N.succ]
    rw [show 2*N.succ = 2*N+1+1 by omega]

private theorem frame_diagonal (s : ℝ) : Line.Fock.frame (√2*s,0) = (s,s) := by
  have h : √2/2 * (√2*s) = s := by
    rw [← mul_assoc,div_mul_eq_mul_div,← sq,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  simp [Line.Fock.frame,h]

variable {a : ℂ} (ha : 0 < a.re) (t : ℝ) {F : ℕ → ℝ → ℂ}
    (hF : ∀ n, Continuous (F n) ∧ (⇑(lineFlow t (Basis.h ha n)) =ᵐ[volume] F n))
    {N : ℕ} {u v : LineH}

include hF in
theorem beam_continuous_identity (hu : u ∈ lineSpan ha N) (hv : v ∈ lineSpan ha N)
    {f g : ℝ → ℂ} (cf : Continuous f) (cg : Continuous g)
    (hf : ⇑(lineFlow t u) =ᵐ[volume] f) (hg : ⇑(lineFlow t v) =ᵐ[volume] g) :
    ∀ x : ℝ × ℝ, f (Line.Fock.frame x).1 * g (Line.Fock.frame x).2 =
      ∑ k ∈ range (2*N+1), ∑ l ∈ range (2*N+1),
        beamCoeff ha u v k l * F k x.1 * F l x.2 := by
  let left := fun x : ℝ × ℝ => f (Line.Fock.frame x).1 * g (Line.Fock.frame x).2
  let right := fun x : ℝ × ℝ => ∑ k ∈ range (2*N+1), ∑ l ∈ range (2*N+1),
      beamCoeff ha u v k l * F k x.1 * F l x.2
  have cl : Continuous left := by unfold left Line.Fock.frame; fun_prop
  have cr : Continuous right := by
    refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ => ?_
    exact (continuous_const.mul ((hF k).1.comp continuous_fst)).mul
      ((hF l).1.comp continuous_snd)
  have ht : ∀ᵐ x ∂pairs, tensor (lineFlow t u) (lineFlow t v) x = f x.1 * g x.2 := by
    filter_upwards [tensor_ae (lineFlow t u) (lineFlow t v),
      Measure.quasiMeasurePreserving_fst.ae hf,Measure.quasiMeasurePreserving_snd.ae hg]
        with x hx h₁ h₂
    rw [hx,h₁,h₂]
  have hl : ⇑(beam (tensor (lineFlow t u) (lineFlow t v))) =ᵐ[pairs] left := by
    filter_upwards [beam_ae (tensor (lineFlow t u) (lineFlow t v)),
      preserves.quasiMeasurePreserving.ae ht] with x hx hy
    exact hx.trans hy
  have hr : ⇑(beam (tensor (lineFlow t u) (lineFlow t v))) =ᵐ[pairs] right := by
    rw [beam_evolution ha t hu hv]
    unfold right
    refine sum_representative _ (fun k x => ∑ l ∈ range (2*N+1),
      beamCoeff ha u v k l * F k x.1 * F l x.2) ?_ _
    intro k
    refine sum_representative _ (fun l x => beamCoeff ha u v k l * F k x.1 * F l x.2) ?_ _
    intro l
    let A := lineFlow t (Basis.h ha k)
    let B := lineFlow t (Basis.h ha l)
    filter_upwards [Lp.coeFn_smul (beamCoeff ha u v k l) (tensor A B),tensor_ae A B,
      Measure.quasiMeasurePreserving_fst.ae (hF k).2,
      Measure.quasiMeasurePreserving_snd.ae (hF l).2] with x hs hx h₁ h₂
    change ((beamCoeff ha u v k l) • tensor A B : Row.K) x = _
    rw [hs,Pi.smul_apply,smul_eq_mul,hx,h₁,h₂,mul_assoc]
  have he : left =ᵐ[volume] right := by
    rw [Measure.volume_eq_prod]
    exact hl.symm.trans hr
  exact congrFun (Measure.eq_of_ae_eq he cl cr)

include hF in
theorem beam_diagonal (hz : ∀ j, F (2*j+1) 0 = 0)
    (hu : u ∈ lineSpan ha N) (hv : v ∈ lineSpan ha N) :
    ∀ᵐ s : ℝ ∂volume, lineFlow t u s * lineFlow t v s =
      ∑ k ∈ range (2*N+1), ∑ j ∈ range (N+1),
        ⟪tensor (Basis.h ha k) (Basis.h ha (2*j)),beam (tensor u v)⟫_ℂ *
          F k (√2*s) * F (2*j) 0 := by
  obtain ⟨f,cf,hf⟩ := flow_representative ha t hF hu
  obtain ⟨g,cg,hg⟩ := flow_representative ha t hF hv
  filter_upwards [hf,hg] with s h₁ h₂
  have he := beam_continuous_identity ha t hF hu hv cf cg hf hg (√2*s,0)
  rw [frame_diagonal] at he
  rw [h₁,h₂,he]
  apply sum_congr rfl
  intro k _
  exact even_terms (fun l => beamCoeff ha u v k l * F k (√2*s) * F l 0)
    (fun j => by simp only [hz,mul_zero]) N

end Strichartz.Free.Gauss.Signed.Coordinates

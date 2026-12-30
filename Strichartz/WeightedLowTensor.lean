module

public import Strichartz.WeightedLowGaussian
import all Strichartz.WeightedLowGaussian
public import Strichartz.WeightedLowIntegral
import all Strichartz.WeightedLowIntegral

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The certified low matrices are the actual Gaussian Gram matrices of
fixed-angular-frequency tensor modes, including the normalization 25/9. -/
noncomputable section
open MeasureTheory Real Finset
open scoped ComplexConjugate InnerProductSpace
namespace Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow
open ProductL2

abbrev TensorH := Lp ℂ 2 ((volume : Measure Plane₂).prod (volume : Measure Plane₂))

def gaussianPairWeight : Smooth.Weight (Plane₂ × Plane₂) where
  val x := gaussianWeight.val x.1*gaussianWeight.val x.2
  meas := (gaussianWeight.meas.comp measurable_fst).mul (gaussianWeight.meas.comp measurable_snd)
  bound x := by
    rw [abs_mul]
    exact mul_le_one₀ (gaussianWeight.bound x.1) (abs_nonneg _) (gaussianWeight.bound x.2)

def gaussianPairAct : TensorH →L[ℂ] TensorH :=
  (25/9:ℂ) • gaussianPairWeight.act ((volume : Measure Plane₂).prod volume)

theorem gaussianPairAct_tensor (f g : PlaneH) :
    gaussianPairAct (tensor f g)=tensor (gaussianAct f) (gaussianAct g) := by
  apply Lp.ext
  have hfa : ∀ᵐ x ∂(volume : Measure Plane₂),gaussianAct f x=
      (5/3:ℂ)*(gaussianWeight.val x:ℂ)*f x := by
    filter_upwards [Lp.coeFn_smul (5/3:ℂ) (gaussianWeight.act volume f),
      gaussianWeight.act_ae f] with x hx hy
    change ((5/3:ℂ) • gaussianWeight.act volume f) x=_
    rw [hx]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [hy]
    ring
  have hga : ∀ᵐ x ∂(volume : Measure Plane₂),gaussianAct g x=
      (5/3:ℂ)*(gaussianWeight.val x:ℂ)*g x := by
    filter_upwards [Lp.coeFn_smul (5/3:ℂ) (gaussianWeight.act volume g),
      gaussianWeight.act_ae g] with x hx hy
    change ((5/3:ℂ) • gaussianWeight.act volume g) x=_
    rw [hx]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [hy]
    ring
  filter_upwards [Lp.coeFn_smul (25/9:ℂ) (gaussianPairWeight.act _ (tensor f g)),
    gaussianPairWeight.act_ae (tensor f g),tensor_ae f g,tensor_ae (gaussianAct f) (gaussianAct g),
    Measure.quasiMeasurePreserving_fst.ae hfa,Measure.quasiMeasurePreserving_snd.ae hga]
      with x hx hy hz ht hf hg
  change ((25/9:ℂ) • gaussianPairWeight.act _ (tensor f g)) x=_
  rw [hx]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [hy,hz,ht,hf,hg]
  simp only [gaussianPairWeight,Complex.ofReal_mul]
  ring

theorem gaussian_tensor_inner (f g h k : PlaneH) :
    ⟪tensor f g,gaussianPairAct (tensor h k)⟫_ℂ=
      ⟪f,gaussianAct h⟫_ℂ*⟪g,gaussianAct k⟫_ℂ := by
  rw [gaussianPairAct_tensor,inner_tensor]

variable {p : PlaneH} {hp : Width (1:ℂ) p} (w : Coordinates hp)

def tensorMode (H l : ℕ) (s : Fin 2) (i : ℕ) : TensorH :=
  tensor (w.modes (i,l,s)) (w.modes (H-i,l,s))

theorem gaussian_tensor_entry (hc : w.c=0) (hd : w.d=0)
    (H l i j : ℕ) (s : Fin 2) (hs : ¬(l=0 ∧ s=1)) :
    ⟪tensorMode w H l s i,gaussianPairAct (tensorMode w H l s j)⟫_ℂ=
      (Projection.Schur.WeightedLow.tensor H l i j:ℂ) := by
  rw [tensorMode,tensorMode,gaussian_tensor_inner,
    gaussian_modes_entry w hc hd i l j l s s hs hs,
    gaussian_modes_entry w hc hd (H-i) l (H-j) l s s hs hs]
  simp only [and_self,if_true,Projection.Schur.WeightedLow.tensor,Complex.ofReal_mul]

end Strichartz.Free.Gauss.Signed.Coordinates.WeightedLow

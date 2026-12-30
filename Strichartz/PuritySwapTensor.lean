module

public import Strichartz.ProductL2
import all Strichartz.ProductL2

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Bilinearity of the tensor product on L² -/
noncomputable section
open MeasureTheory
namespace Strichartz.ProductL2
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}

def tensorMap (μ : Measure α) (ν : Measure β) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 (μ.prod ν) where
  toFun x := {
    toFun := tensor x
    map_add' y z := by
      apply Lp.ext
      filter_upwards [tensor_ae x (y+z),tensor_ae x y,tensor_ae x z,
        Lp.coeFn_add (tensor x y) (tensor x z),
        Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add y z)]
        with p h hy hz he hd
      simp only [h,he,hd,Pi.add_apply,hy,hz,mul_add]
    map_smul' c y := by
      rw [RingHom.id_apply]
      apply Lp.ext
      filter_upwards [tensor_ae x (c • y),tensor_ae x y,
        Lp.coeFn_smul c (tensor x y),Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c y)]
        with p h hy he hd
      simp only [h,he,hd,Pi.smul_apply,hy,smul_eq_mul,mul_left_comm] }
  map_add' x z := by
    apply LinearMap.ext
    intro y
    change tensor (x+z) y = tensor x y + tensor z y
    apply Lp.ext
    filter_upwards [tensor_ae (x+z) y,tensor_ae x y,tensor_ae z y,
      Lp.coeFn_add (tensor x y) (tensor z y),
      Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add x z)]
      with p h hx hz he hd
    simp only [h,he,hd,Pi.add_apply,hx,hz,add_mul]
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change tensor (c • x) y = c • tensor x y
    apply Lp.ext
    filter_upwards [tensor_ae (c • x) y,tensor_ae x y,
      Lp.coeFn_smul c (tensor x y),Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c x)]
      with p h hx he hd
    simp only [h,he,hd,Pi.smul_apply,hx,smul_eq_mul,mul_assoc]

theorem tensorMap_apply (x : Lp ℂ 2 μ) (y : Lp ℂ 2 ν) : tensorMap μ ν x y = tensor x y := rfl

theorem tensor_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ) (e : ι → Lp ℂ 2 μ) (v : κ → Lp ℂ 2 ν) :
    tensor (∑ i ∈ s, a i • e i) (∑ j ∈ t, b j • v j) =
      ∑ i ∈ s, ∑ j ∈ t, (a i*b j) • tensor (e i) (v j) := by
  rw [← tensorMap_apply]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum,
    mul_smul,tensorMap_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

end Strichartz.ProductL2

import ScalarFrameCoherent
import PriceFlag
namespace Erdos137.Price
open NumberField Matrix Finset Erdos137.Scalar Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {K α J : Type} [Field K] [NumberField K] [Fintype α] [Fintype J]
    [DecidableEq α] [LinearOrder J] {q : α → ℕ} {d : J → ℕ} {h : ℕ}
    {C : Matrix α J K} {x : J → α → K} {f : K}
    (c : J → α → 𝓞 K) (y : J → 𝓞 K) (z : α → 𝓞 K)

def subRows (e : Live d h ≃ Live q h) : Matrix (Live d h) (Live d h) (𝓞 K) :=
  Matrix.of fun i j => c i.val (e j).val

omit [NumberField K] in
theorem price_product {F : Type} [NormedField F] (σ : K →+* F)
    {A : Type} [Fintype A] (a : A → K) (ha : ∀ i, a i ≠ 0) :
    price (σ (∏ i, a i)) = ∑ i, price (σ (a i)) := by
  simp only [price,map_prod,norm_prod,Real.log_prod (s:=univ)
    (f:=fun i => ‖σ (a i)‖) (fun i _ => norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr (ha i))),
    sum_neg_distrib]

omit [DecidableEq α] in
theorem sub_price {F : Type} [NormedField F] (σ : K →+* F)
    (e : Live d h ≃ Live q h)
    (he : (cutMatrix e (fun i => x i.val)).det^2 = f^2) (hf : f ≠ 0)
    (hy : ∀ i, (y i:K) ≠ 0) (hz : ∀ i, (z i:K) ≠ 0)
    (hc : ∀ j i, (c j i:K) * z i = (y j:K) * x j i) :
    ((subRows c e).det:K) ≠ 0 ∧
    price (σ ((subRows c e).det:K)) =
      (∑ i : Live d h, price (σ (y i.val:K))) + price (σ f) -
      ∑ i : Live q h, price (σ (z i.val:K)) := by
  let D := cutMatrix e (fun i => x i.val)
  let Z (j : Live d h) := (z (e j).val:K)
  let Y (i : Live d h) := (y i.val:K)
  have hm : (algebraMap (𝓞 K) K).mapMatrix (subRows c e) * Matrix.diagonal Z =
      Matrix.diagonal Y * D := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    exact hc _ _
  have hd : ((subRows c e).det:K) * (∏ j, Z j) = (∏ i, Y i) * D.det := by
    have h' := congrArg Matrix.det hm
    rw [det_mul,det_mul,det_diagonal,det_diagonal,← RingHom.map_det] at h'
    exact h'
  have hn : D.det ≠ 0 := fun h => (pow_ne_zero 2 hf) (he.symm.trans (by rw [h]; simp))
  have hY : (∏ i, Y i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hy _)
  have hZ : (∏ i, Z i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hz _)
  have hM : ((subRows c e).det:K) ≠ 0 :=
    left_ne_zero_of_mul ((ne_of_eq_of_ne hd (mul_ne_zero hY hn)))
  have hp : price (σ D.det) = price (σ f) := by
    rcases eq_or_eq_neg_of_sq_eq_sq D.det f he with h|h
    · rw [h]
    · rw [h,map_neg,price,price,norm_neg]
  have h' := congrArg (fun u => price (σ u)) hd
  simp only [map_mul,price_mul ((map_ne_zero σ).mpr hM) ((map_ne_zero σ).mpr hZ),
    price_mul ((map_ne_zero σ).mpr hY) ((map_ne_zero σ).mpr hn),hp] at h'
  have hnz : (∑ i, price (σ (Z i))) = ∑ i : Live q h, price (σ (z i.val:K)) :=
    e.sum_comp fun i => price (σ (z i.val:K))
  rw [price_product σ Z (fun i => hz _),price_product σ Y (fun i => hy _),hnz] at h'
  exact ⟨hM,eq_sub_of_add_eq h'⟩

end
end Erdos137.Price
#print axioms Erdos137.Price.sub_price

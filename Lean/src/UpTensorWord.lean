import ScalarFrameLive
namespace Erdos137.Calibration
open Finset NumberField Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {K P : Type} [Field K] [NumberField K] [Fintype P] [DecidableEq P]
  {m : P → ℕ} {n : ℕ} (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
  (e : Fin n ≃ (∀ i, Fin (m i)))

def productRow (j : Fin n) (a : ∀ i, Fin (m i)) : 𝓞 K :=
  ∏ i, M i (e j i) (a i)

def sliceRow (j : Fin n) (i : P) :
    (Fin (m i) → 𝓞 K) →ₗ[𝓞 K] ((∀ r, Fin (m r)) → 𝓞 K) where
  toFun x a := x (a i) * ∏ r ∈ univ.erase i, M r (e j r) (a r)
  map_add' x y := by funext a; simp [add_mul]
  map_smul' c x := by funext a; simp [mul_assoc]

theorem slice_update (j : Fin n) (i : P) (l : Fin (m i)) :
    sliceRow M e j i (M i l) = productRow M e (e.symm (Function.update (e j) i l)) := by
  funext a
  unfold productRow
  rw [e.apply_symm_apply,← mul_prod_erase _ _ (mem_univ i)]
  simp only [Function.update_self]
  simp only [sliceRow,LinearMap.coe_mk,AddHom.coe_mk]
  congr 1
  refine prod_congr rfl ?_
  intro k hk
  rw [Function.update_of_ne (mem_erase.mp hk).1]

theorem slice_self (j : Fin n) (i : P) :
    sliceRow M e j i (M i (e j i)) = productRow M e j := by
  simpa using slice_update M e j i (e j i)

omit [Fintype P] in
theorem prior_update (he : Monotone e.symm) (j : Fin n) (i : P)
    {l : Fin (m i)} (hl : l < e j i) : e.symm (Function.update (e j) i l) < j := by
  have hs : StrictMono e.symm := he.strictMono_of_injective e.symm.injective
  have h : Function.update (e j) i l < e j := by
    refine lt_of_le_not_ge ?_ ?_
    · intro k
      by_cases h : k = i
      · subst k; simpa using hl.le
      rw [Function.update_of_ne h]
    · exact fun h => hl.not_ge (by simpa using h i)
  simpa using hs h
end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.slice_self
#print axioms Erdos137.Calibration.prior_update

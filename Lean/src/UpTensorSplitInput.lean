import UpTensorLanes
namespace Erdos137.Calibration
open NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open scoped Classical
noncomputable section

variable {K G A X Y : Type} [Field K] [NumberField K] {n : ℕ}
    (e : G × (Fin n ⊕ Fin n) ≃ A)
    (f : (G × Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
    (g : (G × Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))

/-- Restrict the coefficient function separately to the two disjoint blocks. -/
def splice : (A → 𝓞 K) →ₗ[𝓞 K] (X × Y → 𝓞 K) where
  toFun a z := f (fun b => a (e (b.1,.inl b.2))) z.1 + g (fun b => a (e (b.1,.inr b.2))) z.2
  map_add' a b := by
    let l := fun a : A → 𝓞 K => fun b : G × Fin n => a (e (b.1,.inl b.2))
    let r := fun a : A → 𝓞 K => fun b : G × Fin n => a (e (b.1,.inr b.2))
    funext z
    change f (l a + l b) z.1 + g (r a + r b) z.2 =
      (f (l a) z.1 + g (r a) z.2) + (f (l b) z.1 + g (r b) z.2)
    simp only [map_add,Pi.add_apply,add_add_add_comm]
  map_smul' a b := by
    let l := fun u : G × Fin n => b (e (u.1,.inl u.2))
    let r := fun u : G × Fin n => b (e (u.1,.inr u.2))
    funext z
    change f (a • l) z.1 + g (a • r) z.2 = a • (f l z.1 + g r z.2)
    simp only [map_smul,Pi.smul_apply,smul_add]

variable [DecidableEq G] [DecidableEq A]
omit [NumberField K] in
theorem splice_left (b : G × Fin n) :
    splice e f g (Pi.single (e (b.1,.inl b.2)) 1) =
    fun z => f (Pi.single b 1) z.1 := by
  have hl : (fun u : G × Fin n =>
      (Pi.single (e (b.1,.inl b.2)) (1:𝓞 K) : A → 𝓞 K) (e (u.1,.inl u.2))) = Pi.single b 1 := by
    ext u
    simp [Pi.single_apply,Prod.ext_iff]
  have hr : (fun u : G × Fin n =>
      (Pi.single (e (b.1,.inl b.2)) (1:𝓞 K) : A → 𝓞 K) (e (u.1,.inr u.2))) = 0 := by
    ext u
    simp [Pi.single_apply]
  funext z
  simp only [splice,LinearMap.coe_mk,AddHom.coe_mk,hl,hr,map_zero,Pi.zero_apply,add_zero]

omit [NumberField K] in
theorem splice_right (b : G × Fin n) :
    splice e f g (Pi.single (e (b.1,.inr b.2)) 1) =
    fun z => g (Pi.single b 1) z.2 := by
  have hl : (fun u : G × Fin n =>
      (Pi.single (e (b.1,.inr b.2)) (1:𝓞 K) : A → 𝓞 K) (e (u.1,.inl u.2))) = 0 := by
    ext u
    simp [Pi.single_apply]
  have hr : (fun u : G × Fin n =>
      (Pi.single (e (b.1,.inr b.2)) (1:𝓞 K) : A → 𝓞 K) (e (u.1,.inr u.2))) = Pi.single b 1 := by
    ext u
    simp [Pi.single_apply,Prod.ext_iff]
  funext z
  simp only [splice,LinearMap.coe_mk,AddHom.coe_mk,hl,hr,map_zero,Pi.zero_apply,zero_add]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.splice_left
#print axioms Erdos137.Calibration.splice_right

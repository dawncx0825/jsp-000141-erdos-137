import UpTensorLaneBill

namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open scoped Classical BigOperators
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] {m : P → ℕ} (p : P) (t : Fin (m p))
    {K : Type} [Field K] [NumberField K] (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))

/-- The old tensor may mix every packet within a fixed letter. -/
def oldRow (g h : OtherWords p t) : 𝓞 K :=
  ∏ r ∈ univ.erase p, M r (g.val r) (h.val r)

omit [NumberField K] in
theorem erase_letter (hp : M p = 1) (g h : OtherWords p t) (i j : Fin (m p)) :
    (∏ r, M r (plainWords p t (g,i) r) (plainWords p t (h,j) r)) =
      if i = j then oldRow p t M g h else 0 := by
  rw [← mul_prod_erase _ _ (mem_univ p),plain_at,plain_at,hp,Matrix.one_apply]
  split
  · rw [one_mul]
    exact prod_congr rfl fun r hr => by
      rw [plain_off p t g i r (mem_erase.mp hr).1, plain_off p t h j r (mem_erase.mp hr).1]
  · exact zero_mul _

variable {X : Fin (m p) → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (A : ∀ i, Env (X i)) {b : ℕ} (c : Fin b → Cut)
    (f : ∀ i, Fin b → OtherWords p t → X i → 𝓞 K)
    (hf : ∀ i u h, (A i).Typed (c u).J (f i u h))

def letterForm (i : Fin (m p)) (u : Fin b) (g : OtherWords p t) (x : X i) :=
  ∑ h, oldRow p t M g h * f i u h x

include hf in
theorem letter_typed (i : Fin (m p)) (u : Fin b) (g : OtherWords p t) :
    (A i).Typed (c u).I (letterForm p t M f i u g) := by
  refine Env.Typed.mono ?_ (c u).le
  intro x y hxy
  exact sum_congr rfl fun h _ => congrArg (oldRow p t M g h * ·) (hf i u h hxy)

/-- Assemble the literal observations without choosing basepoints in the other factors. -/
def letters (u : Fin b) :
    (Word m → 𝓞 K) →ₗ[𝓞 K] ((∀ i, X i) → 𝓞 K) where
  toFun a x := ∑ j : Word m, a j * f (j p) u (forgetWord p t j) (x (j p))
  map_add' a b := by funext x; simp [add_mul,sum_add_distrib]
  map_smul' a b := by funext x; simp [mul_sum,mul_assoc]

theorem letters_single (u : Fin b) (j : Word m) (x : ∀ i, X i) :
    datum (letters p t f u) j x = f (j p) u (forgetWord p t j) (x (j p)) := by
  simp only [datum, letters, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_eq_single j]
  · simp
  · intro a _ ha; simp [Pi.single_eq_of_ne ha]
  simp

include hf in
theorem letters_typed (u : Fin b) (j : Word m) :
    (Env.pi A).Typed (c u).J (datum (letters p t f u) j) := by
  intro x y h
  rw [letters_single,letters_single]
  exact hf _ _ _ (h _)

theorem letters_row (hp : M p = 1) (u : Fin b) (g : OtherWords p t) (i : Fin (m p)) :
    wordForm M (letters p t f u) (plainWords p t (g,i)) =
      fun x => letterForm p t M f i u g (x i) := by
  funext x
  unfold wordForm letterForm
  rw [datum_expand,← (plainWords p t).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  simp only [erase_letter p t M hp,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  have hs := letters_single p t f u (plainWords p t (h,i)) x
  change datum _ _ _ = f ((plainWords p t).symm (plainWords p t (h,i))).2 u
    ((plainWords p t).symm (plainWords p t (h,i))).1 (x _) at hs
  rw [Equiv.symm_apply_apply] at hs
  rw [hs]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.erase_letter
#print axioms Erdos137.Calibration.letters_row
#print axioms Erdos137.Calibration.letters_typed

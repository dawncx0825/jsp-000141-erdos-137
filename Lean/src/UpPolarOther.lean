import UpPolarLane
namespace Erdos137.Calibration
open Finset NumberField
open scoped Classical BigOperators
noncomputable section
variable {P : Type} [DecidableEq P] {m : P → ℕ} (p : P) (t : Fin (m p))

abbrev OtherWords := {w : Word m // w p = t}

def forgetWord (w : Word m) : OtherWords p t :=
  ⟨Function.update w p t, by simp⟩

def reverseWords : OtherWords p t × Fin (m p) ≃ Word m where
  toFun a := Function.update a.1.val p a.2.rev
  invFun w := (forgetWord p t w, (w p).rev)
  left_inv := by
    rintro ⟨⟨w,hw⟩,i⟩
    simp [forgetWord,← hw]
  right_inv := by
    intro w
    simp [forgetWord]

theorem reverseWords_anti (g : OtherWords p t) :
    StrictAnti fun i => reverseWords p t (g,i) :=
  reversed_lane g.val p

theorem forgetWord_mono : Monotone (forgetWord p t) := by
  intro a b hab
  change Function.update a p t ≤ Function.update b p t
  intro k
  by_cases hk : k = p
  · subst k; simp
  simpa [Function.update_of_ne hk] using hab k

variable {K Y : Type} [Field K] {n : ℕ}
def laneForm (f : Fin n → Y → 𝓞 K) : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K) where
  toFun a := ∑ i, a i • f i
  map_add' := by simp [add_smul,sum_add_distrib]
  map_smul' := by simp [smul_sum,mul_smul]

theorem laneForm_basis (f : Fin n → Y → 𝓞 K) (i : Fin n) :
    laneForm f (basis i) = f i := by
  change ∑ j, (basis i j : 𝓞 K) • f j = f i
  rw [sum_eq_single i]
  · simp [basis]
  · intro j _ hj; simp [basis,Pi.single_eq_of_ne hj]
  simp

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.reverseWords_anti
#print axioms Erdos137.Calibration.forgetWord_mono
#print axioms Erdos137.Calibration.laneForm_basis

import UpTensorSplitBox
import UpPolarJointLane
namespace Erdos137.Calibration
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open scoped Classical
noncomputable section
variable {K P X Y : Type} [Field K] [NumberField K] {n : ℕ}
    [Fintype P] [DecidableEq P] (p : P) (t : Fin (n+n))
    (M : P → Matrix (Fin (n+n)) (Fin (n+n)) (𝓞 K))
local notation "wd" => (fun _ : P => n+n)
local notation "Rows" => OtherWords (m:=fun _ : P => n+n) p t

def twinIndex : Rows × (Fin n ⊕ Fin n) ≃ (P → Fin (n+n)) :=
  ((Equiv.refl _).prodCongr finSumFinEquiv).trans (plainWords (m:=wd) p t)

def halfCoeffs (g : Rows) :
    (Fin n → 𝓞 K) →ₗ[𝓞 K] (Rows × Fin n → 𝓞 K) where
  toFun x a := x a.2 * ∏ u ∈ univ.erase p, M u (g.val u) (a.1.val u)
  map_add' x y := by funext a; simp [add_mul]
  map_smul' c x := by funext a; simp [mul_assoc]

theorem half_coeffs (g : Rows) (x : Fin (n+n) → 𝓞 K) (ι : Fin n → Fin n ⊕ Fin n) :
    (fun a : Rows × Fin n => laneCoeffs (m:=wd) p t M g x (twinIndex p t (a.1,ι a.2))) =
      halfCoeffs p t M g (fun j => x (finSumFinEquiv (ι j))) := by
  funext a
  let j := finSumFinEquiv (ι a.2)
  change x (plainWords (m:=wd) p t (a.1,j) p) *
      (∏ u ∈ univ.erase p, M u (g.val u) (plainWords (m:=wd) p t (a.1,j) u)) =
    x j * (∏ u ∈ univ.erase p, M u (g.val u) (a.1.val u))
  rw [plain_at (m:=wd) p t a.1 j]
  refine congrArg (x j * ·) (prod_congr rfl fun u hu => ?_)
  rw [plain_off (m:=wd) p t a.1 j u (mem_erase.mp hu).1]

theorem priming_splice (f : (Rows × Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
    (g : (Rows × Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K)) (v : Rows) (x : Fin (n+n) → 𝓞 K) :
    primingForm (m:=wd) p t M (splice (twinIndex p t) f g) v x =
      firstOf (f.comp (halfCoeffs p t M v)) Y (fun j => x (finSumFinEquiv (.inl j))) +
      lastOf (g.comp (halfCoeffs p t M v)) X (fun j => x (finSumFinEquiv (.inr j))) := by
  funext z
  simp only [primingForm,LinearMap.comp_apply,splice,LinearMap.coe_mk,AddHom.coe_mk]
  rw [half_coeffs p t M v x Sum.inl,half_coeffs p t M v x Sum.inr]
  rfl

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.half_coeffs
#print axioms Erdos137.Calibration.priming_splice

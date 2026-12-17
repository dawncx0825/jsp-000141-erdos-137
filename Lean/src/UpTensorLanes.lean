import UpTensorPacked
import UpPolarOther
import UpPolarRowTest
namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open scoped Classical BigOperators
noncomputable section
variable {P : Type} [DecidableEq P] {m : P → ℕ} (p : P) (t : Fin (m p))

def plainWords : OtherWords p t × Fin (m p) ≃ Word m where
  toFun a := Function.update a.1.val p a.2
  invFun w := (forgetWord p t w, (w p))
  left_inv := by
    rintro ⟨⟨w,hw⟩,i⟩
    simp [forgetWord,← hw]
  right_inv := by
    intro w
    simp [forgetWord]


theorem plain_at (g : OtherWords p t) (i : Fin (m p)) :
    plainWords p t (g,i) p = i := by simp [plainWords]

theorem plain_off (g : OtherWords p t) (i : Fin (m p)) (u : P) (hu : u ≠ p) :
    plainWords p t (g,i) u = g.val u := by
  simp [plainWords,Function.update_of_ne hu]

variable {K Y : Type} [Field K] [NumberField K] [Fintype P]
    (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))

def laneCoeffs (g : OtherWords p t) :
    (Fin (m p) → 𝓞 K) →ₗ[𝓞 K] (Word m → 𝓞 K) where
  toFun x a := x (a p) * ∏ u ∈ univ.erase p, M u (g.val u) (a u)
  map_add' x y := by funext a; simp [add_mul]
  map_smul' c x := by funext a; simp [mul_assoc]

def primingForm (Φ : (Word m → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K)) (g : OtherWords p t) :=
  Φ.comp (laneCoeffs p t M g)

theorem lane_word (Φ : (Word m → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
    (g : OtherWords p t) (i : Fin (m p)) :
    wordForm M Φ (plainWords p t (g,i)) = primingForm p t M Φ g (M p i) := by
  unfold wordForm primingForm
  rw [LinearMap.comp_apply]
  refine congrArg Φ (funext fun a => ?_)
  rw [← mul_prod_erase _ _ (mem_univ p),plain_at]
  simp only [laneCoeffs,LinearMap.coe_mk,AddHom.coe_mk]
  congr 1
  refine prod_congr rfl fun u hu => ?_
  rw [plain_off p t g i u (mem_erase.mp hu).1]

theorem lane_unchanged (M' : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
    (heq : ∀ i, i ≠ p → M i = M' i)
    (Φ : (Word m → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K)) (g : OtherWords p t) :
    primingForm p t M Φ g = primingForm p t M' Φ g := by
  apply LinearMap.ext
  intro x
  simp only [primingForm,LinearMap.comp_apply]
  refine congrArg Φ (funext fun a => ?_)
  simp only [laneCoeffs,LinearMap.coe_mk,AddHom.coe_mk]
  congr 1
  refine prod_congr rfl fun u hu => ?_
  rw [heq u (mem_erase.mp hu).1]

variable [Fintype Y] [Nonempty Y] {A : Env Y} {b : ℕ} (c : Fin b → Cut)
    (Φ : Fin b → (Word m → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
    (ha : ∀ u i, A.Typed (c u).J (datum (Φ u) i))

include ha in
theorem priming_typed (u : Fin b) (g : OtherWords p t) (x) :
    A.Typed (c u).J (primingForm p t M (Φ u) g x) :=
  datum_typed (Φ u) (ha u) (laneCoeffs p t M g x)

/-- Reindex the actual tensor test without changing its prior or literal readings. -/
theorem pack_lanes [IsGalois ℚ K] [Profiles] (T : Test K A) (d : Word m → ℝ)
    (o : OtherWords p t → ℝ) (h : Fin (m p) → ℝ)
    (hd : ∀ g i, d (plainWords p t (g,i)) = o g + h i) :
    pack M c Φ ha T d = T + rowTest
      (fun a : Fin b × OtherWords p t => c a.1)
      (fun a i => primingForm p t M (Φ a.1) a.2 (M p i))
      (fun a i => (priming_typed p t M c Φ ha a.1 a.2 (M p i)).mono (c a.1).le)
      (fun a i => o a.2 + h i) := by
  unfold pack batch rowTest
  rw [Fintype.sum_prod_type]
  refine congrArg (T + ·) (sum_congr rfl fun u _ => ?_)
  rw [← (plainWords p t).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => sum_congr rfl fun i _ => ?_
  exact congrArg₂ Test.tap (Tap.ext rfl (lane_word p t M (Φ u) g i) rfl) (hd g i)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.plain_at
#print axioms Erdos137.Calibration.plain_off
#print axioms Erdos137.Calibration.lane_word
#print axioms Erdos137.Calibration.lane_unchanged
#print axioms Erdos137.Calibration.priming_typed
#print axioms Erdos137.Calibration.pack_lanes

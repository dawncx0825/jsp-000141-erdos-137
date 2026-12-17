import UpTensorLanes
import UpTensorInverse

namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open scoped Classical BigOperators
noncomputable section

variable {K Y P : Type} [Field K] [NumberField K] [Fintype P] [DecidableEq P]
  {m : P → ℕ} (p : P) (t : Fin (m p))
  (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
  (G : OtherWords p t → (Fin (m p) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  (W : Matrix (Word m) (Word m) (𝓞 K))

/-- Pull a family of prescribed observations back through an invertible tensor. -/
def rebuild : (Word m → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K) where
  toFun a := ∑ g, G g (fun i => ∑ u, a u * W u (plainWords p t (g,i)))
  map_add' a b := by
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    rw [← map_add]
    rfl
  map_smul' a b := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,RingHom.id_apply,smul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [← map_smul]
    rfl

omit [NumberField K] in
theorem rebuild_row (hw : whole M * W = 1) (g : OtherWords p t) (j : Fin (m p)) :
    rebuild p t G W (whole M (plainWords p t (g,j))) = G g (Pi.single j 1) := by
  simp only [rebuild,LinearMap.coe_mk,AddHom.coe_mk,← Matrix.mul_apply,hw]
  rw [sum_eq_single g]
  · apply congrArg (G g)
    funext i
    simp [Matrix.one_apply,Pi.single_apply,eq_comm]
  · intro l _ hl
    have hz : (fun i => (1 : Matrix (Word m) (Word m) (𝓞 K))
        (plainWords p t (g,j)) (plainWords p t (l,i))) = 0 := by
      funext i
      simp [Ne.symm hl]
    rw [hz,map_zero]
  · simp

theorem priming_rebuild (hm : M p = 1) (hw : whole M * W = 1) (g : OtherWords p t) :
    primingForm p t M (rebuild p t G W) g = G g := by
  have hs (j : Fin (m p)) : primingForm p t M (rebuild p t G W) g (Pi.single j 1) =
      G g (Pi.single j 1) := by
    have hj : M p j = Pi.single j 1 := by
      rw [hm]
      ext i
      simp [Matrix.one_apply,Pi.single_apply,eq_comm]
    rw [← hj,← lane_word, hj]
    exact rebuild_row p t M G W hw g j
  apply LinearMap.ext
  intro x
  have hx : x = ∑ j, x j • (Pi.single j (1:𝓞 K) : Fin (m p) → 𝓞 K) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hx,map_sum,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,map_smul,hs]

theorem realize_lanes (hm : M p = 1) (hu : ∀ i, IsUnit (M i))
    {A : Env Y} {J : Sector} (hg : ∀ g a, A.Typed J (G g a)) :
    ∃ Φ : (Word m → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K),
      (∀ a, A.Typed J (Φ a)) ∧ ∀ g, primingForm p t M Φ g = G g := by
  choose T hT using fun i => (hu i).exists_right_inv
  have hw : whole M * whole T = 1 := by
    rw [whole_mul,show (fun i => M i * T i) = fun _ => 1 from funext hT,whole_id]
  refine ⟨rebuild p t G (whole T),?_,priming_rebuild p t M G _ hm hw⟩
  intro a x y h
  simp only [rebuild,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply]
  exact sum_congr rfl fun g _ => hg g _ h

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.priming_rebuild
#print axioms Erdos137.Calibration.realize_lanes

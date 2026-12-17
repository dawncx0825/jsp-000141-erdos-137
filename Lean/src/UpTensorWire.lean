import UpTensorCost
import ScalarFrameProductInputs

namespace Erdos137.Calibration
open Finset NumberField Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {K P : Type} [Field K] [NumberField K] [Fintype P] [DecidableEq P]
  {m : P → ℕ} {n : ℕ} (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
  (e : Fin n ≃ (∀ i, Fin (m i)))
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price Erdos137.Scalar.Frame
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter ProbeCalculus.BProbe
open scoped BigOperators
variable {α β : Type}

variable (R : Ledger K P α β m) (N : ℕ)
  [IsGalois ℚ K] [Profiles] {v : FinPlace K} {B : ℝ}
  {Y : Type} [Fintype Y] [Nonempty Y] {A : Env Y}
  {κ : ℝ} (L : ScaledModel v κ) (c : Cut)
  (Φ : ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))

omit [NumberField K] [IsGalois ℚ K] [Profiles] [Fintype Y] [Nonempty Y] in
theorem datum_expand (a : (∀ i, Fin (m i)) → 𝓞 K) (x : Y) :
    Φ a x = ∑ j, a j * datum Φ j x := by
  have he : a = ∑ j, a j • (Pi.single j (1:𝓞 K) : (∀ r, Fin (m r)) → 𝓞 K) := by
    ext j
    rw [Finset.sum_apply,sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl.symm]
    simp
  conv_lhs => rw [he,map_sum,Finset.sum_apply]
  exact sum_congr rfl fun j _ => by rw [map_smul]; rfl

omit [IsGalois ℚ K] [Profiles] in
theorem datum_typed {J : Sector} (h : ∀ j, A.Typed J (datum Φ j))
    (a : (∀ i, Fin (m i)) → 𝓞 K) : A.Typed J (Φ a) := by
  intro x y hx
  rw [datum_expand,datum_expand]
  exact sum_congr rfl fun j _ => congrArg (a j * ·) (h j hx)

variable {W : World L.series} {x : W.Val (fun _ => Y)}

omit [IsGalois ℚ K] in
theorem datum_tap {H : ℝ} {k : ℕ}
    (h : ∀ j, W.HasTapMod c H k (fun l w => datum Φ j (x l w)))
    (a : (∀ i, Fin (m i)) → 𝓞 K) :
    W.HasTapMod c H k (fun l w => Φ a (x l w)) := by
  simp_rw [datum_expand]
  exact World.hasTapMod_pointwise_sum (s:=univ)
    (x:=fun j l w => a j * datum Φ j (x l w))
    (fun j _ => (h j).mul_left _)

omit [IsGalois ℚ K] in
theorem datum_emits {H : ℝ} {J : Sector} {τ : Gal(K/ℚ)} {D : Band}
    {k : ℕ} (j : Fin n) (i : P) (l : Fin (m i))
    (h : ∀ a : ∀ r, Fin (m r), a i = l →
      Cold.Emits L W τ J D k H (fun t w => datum Φ a (x t w))) :
    Cold.Emits L W τ J D k H (fun t w => Φ (sliceRow M e j i (Pi.single l 1)) (x t w)) := by
  simp_rw [datum_expand]
  generalize (univ : Finset (∀ r, Fin (m r))) = s
  let b := sliceRow M e j i (Pi.single l 1)
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact .tap World.hasTapMod_zero
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    by_cases hh : a i = l
    · exact .add (.smul (h a hh) (b a)) ih
    simpa only [sliceRow,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_eq_of_ne hh,zero_mul,
      zero_add] using ih

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.datum_emits
#print axioms Erdos137.Calibration.datum_tap

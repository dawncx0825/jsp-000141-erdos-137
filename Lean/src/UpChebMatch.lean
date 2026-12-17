import UpChebAmounts
import UpChebMass
namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Real Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] [IsGalois ℚ E] (hF : Module.finrank ℚ F = 2)
  {t : ℝ} (m : Mesh t) (N X : ℕ)

open Erdos137.Shift
variable {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
  {I : Type} [Fintype I] (V U : I → Actual E)

theorem sum_width
    (h : ∀ i g, knots 1 t (V i g) ⊆ m.s)
    (hc : ∀ i g u, 0 < u → (cutVal t g u (V i):ℝ) = observe t (V i) g u) :
    (∑ i, (packet hζ 1 t (V i)).R) =
      ∑ g, ∑ l, (∑ i, (amounts m (V i) g l:ℝ)) * (m.band l).width := by
  simp_rw [fun i => amp_sum m hζ (V i) (h i) (hc i)]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]
  simp only [sum_mul]

theorem sync
    (h : ∀ i g, knots 1 t (V i g) ⊆ m.s)
    (h' : ∀ i g, knots 1 t (U i g) ⊆ m.s)
    (hc : ∀ g u, 0 < u → ∀ i,
      (cutVal t g u (V i):ℝ) = observe t (V i) g u ∧
      (cutVal t g u (U i):ℝ) = observe t (U i) g u)
    (hb : ∀ g l, (∑ i, (amounts m (V i) g l:ℝ)) =
      (∑ j, (bySlot hF m N X g l j:ℝ)) + ∑ i, (amounts m (U i) g l:ℝ))
    (ht : (∑ i, (packet hζ 1 t (V i)).R) =
      (Module.finrank ℚ E:ℝ)*(((2*N:ℕ):ℝ)+1)*(2*N:ℕ)*(Trace.profile X).R +
      ∑ i, (packet hζ 1 t (U i)).R) :
    principalRate hF m N X E = (2*N:ℕ)*(Trace.profile X).R := by
  rw [sum_width m hζ V h (fun i g u hu => (hc g u hu i).1),
    sum_width m hζ U h' (fun i g u hu => (hc g u hu i).2)] at ht
  simp only [hb,add_mul _ _ (Band.width _),sum_add_distrib] at ht
  rw [principal_total,add_left_inj,← IsGalois.card_aut_eq_finrank ℚ E,Nat.card_eq_fintype_card,
    mul_assoc _ ((2*N:ℕ):ℝ) (Trace.profile X).R] at ht
  exact mul_left_cancel₀ (by positivity) ht

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.sync

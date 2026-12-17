import UpTapScope
import UpTapLane
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Clear
open scoped Classical
noncomputable section
variable {E I N U X : Type} [Field E] [NumberField E]
  [Fintype I] [Fintype N] [Fintype U] [DecidableEq I] [DecidableEq N]
  {A : Env X} (M : I → N → 𝓞 E) (o : N → ℕ) (q : I → ℕ)
  (Y : Bundle E U A) (π : U → N)
  (Φ : (I ⊕ N → 𝓞 E) →ₗ[𝓞 E] (X → 𝓞 E))

def tracks : Prop := ∀ a i, Y.y a i = Φ (letter I (Pi.single (π i) 1)) a

def projected (H : Matrix U U (𝓞 E)) (i : U) : N → 𝓞 E :=
  ∑ j, H i j • Pi.single (π j) 1

def liftLetter (E I N : Type) [Field E] [NumberField E] :
    (N → 𝓞 E) →ₗ[𝓞 E] (I ⊕ N → 𝓞 E) where
  toFun := letter I
  map_add' _ _ := by funext j; cases j <;> simp [letter]
  map_smul' _ _ := by funext j; cases j <;> simp [letter]

variable {v : FinPlace E} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

def evalAt (x : W.Val (fun _ => X)) :
    (I ⊕ N → 𝓞 E) →ₗ[𝓞 E] W.Val (fun _ => 𝓞 E) where
  toFun r l w := Φ r (x l w)
  map_add' _ _ := by funext l w; simp
  map_smul' _ _ := by funext l w; simp

theorem tracks_eval (h : tracks Y π Φ) (H : Matrix U U (𝓞 E))
    (x : W.Val (fun _ => X)) (i : U) :
    applied H (Y.values x) i = evalAt Φ x (letter I (projected π H i)) := by
  change _ = evalAt Φ x (liftLetter E I N (∑ j, H i j • Pi.single (π j) 1))
  rw [map_sum,map_sum]
  funext l w
  simp only [Finset.sum_apply,applied,Bundle.values,map_smul,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [h (x l w) k]
  rfl

end
end Erdos137.Taps
#print axioms Erdos137.Taps.tracks_eval

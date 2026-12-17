import UpChebLoaded
import UpTapSingle
import UpChebHigh
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open Erdos137.Scalar Erdos137.Up Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F E] [Algebra K E]
  {I : Type} [Fintype I] [DecidableEq I] (σ : Gal(E/ℚ)) (v : FinPlace E)

open NeutralSubstitution (cooling denominators cooling_pos)
open Erdos137.PrimeSplit
attribute [local instance] Reading.finite Reading.nonempty
variable [IsGalois ℚ E] [Profiles] {R : Reading E}
    {D B₀ : Band} {δ d t : ℝ} (m : Mesh t)
    (B : Gal(E/ℚ) → ↥m.s → ℕ) (C : ↥m.s → ℕ)
    {n : ℕ} (Y : Bundle E (Fin (n+1)) R.env)
    (z : Fin 2 → 𝓞 E) (u : E)
    (fl : FinPlace E → Erdos364.Relative.Flag F)

def primary (E : Type) [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (b : Erdos364.Relative.Flag F) :=
  rho n (Matrix.of (b.coeff E))

def weights (n : ℕ) (b : Erdos364.Relative.Flag F) (j : Fin (n+1)) :=
  ((j.val:ℝ) - n/2) * b.w

def gets {I : Type} [Fintype I] (Y : Bundle E I R.env) :=
  ∀ (v : FinPlace E) (r : ℝ), receives v R.κ_pos r Y (R.neutral.scale r)

theorem primary_single (lower : Jets.Lower E)
    (hI : ∀ i, m.band i ≤ B₀) (hδ : 0 < δ) (hu : (z 1:E) = (z 0:E)*u)
    (hn : gets Y)
    (hs : ∀ v ∉ R.S, normal F v z u → ∀ a, a ∈ Set.Ioc (0:ℝ) 1 →
      loaded F v a δ R.κ_pos (R.neutral.scale a) m B C Y z)
    (h : highBand σ m C B (fun g : Gal(E/F) => σ (g.symm u)) R.S fl n d D) :
    Family.single Y (fun v => primary E n (fl v)) (fun v => weights n (fl v))
      B₀ δ (fun v => normal F v z u) d σ D := by
  obtain ⟨U,hU,hv,hh,hi⟩ := h
  refine ⟨U,hU,fun v i j => hi v i j _ D.lt.le le_rfl,?_,?_⟩
  · intro v h
    obtain ⟨Q,hQ,hq⟩ := hv v h
    refine ⟨Q,?_,fun i j w hl hu => ?_⟩
    · simp only [primary,conjugate_rho]
      exact hQ
    · simp only [weights,← mul_assoc]
      exact hq i j w hl hu
  · intro v h a ha hc L _
    refine action σ v R.κ_pos _ m B C Y z u lower hI hδ hu (hn v a) ?_ (hh v h)
    intro h'
    obtain ⟨h₁,h₂⟩ := hc h'
    exact ⟨h₁,h₂,hs v h h₁ a ⟨h₂ ▸ cooling_pos hδ,ha.2⟩⟩

end
end Erdos137.Taps
#print axioms Erdos137.Taps.primary_single

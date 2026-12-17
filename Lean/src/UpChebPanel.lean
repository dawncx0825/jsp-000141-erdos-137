import UpChebSecondary
import UpChebPricing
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

open Family
namespace Panel
variable {J Z : Type} [Fintype J] [Fintype Z]
    (V : J → Gal(E/ℚ) → ↥m.s → ℕ)

abbrev Idx (Z J : Type) := Z ⊕ (Z × J)

def rank (n : ℕ) : Idx Z J → ℕ := Sum.elim (fun _ => n+1) (fun _ => 1)

def H (n : ℕ) (v : FinPlace E) :
    ∀ i : Idx Z J, Matrix (Fin (rank n i)) (Fin (rank n i)) (𝓞 E)
  | .inl _ => primary E n (fl v)
  | .inr _ => 1

def w (n : ℕ) (v : FinPlace E) :
    ∀ i : Idx Z J, Fin (rank n i) → ℝ
  | .inl _ => weights n (fl v)
  | .inr _ => fun _ => 0

def rate (F : Type) [Field F] [NumberField F] [Algebra F E] (n : ℕ) : Idx Z J → ℝ :=
  Sum.elim (fun _ => allRate m B E+n*halfRate m C E Gal(E/F))
    (fun i => allRate m (V i.2) E)

variable (W : ∀ i : Idx Z J, Bundle E (Fin (rank n i)) R.env)

def fed (F : Type) [Field F] [NumberField F] [Algebra F E]
    (v : FinPlace E) (a δ : ℝ) : Prop :=
  (∀ k : Z, loaded F v a δ R.κ_pos (R.neutral.scale a) m B C (W (.inl k)) z) ∧
  ∀ (k : Z) (j : J) g l, ordinary v m R.κ_pos a δ (V j) (W (.inr (k,j)))
    (R.neutral.scale a) g l

theorem together [JetAPI E] (lower : Jets.Lower E)
    (hI : ∀ i, m.band i ≤ B₀) (hδ : 0 < δ) (hu : (z 1:E) = (z 0:E)*u)
    (hn : ∀ i, gets (W i)) {ε : ℝ}
    (hs : ∀ v ∉ R.S, normal F v z u → ∀ a, a ∈ Set.Ioc (0:ℝ) 1 →
      fed m B C z V W F v a δ)
    (hmain : allRate m B E+n*halfRate m C E Gal(E/F) ≠ 0)
    (h : highBand σ m C B (fun g : Gal(E/F) => σ (g.symm u)) R.S fl n
        (allRate m B E+n*halfRate m C E Gal(E/F)-ε) D ∧ auxiliary m V R.S ε σ D) :
    fits W (H fl n) (w fl n) B₀ δ (fun v => normal F v z u)
      (less (rate m B C V F n) ε) σ D := by
  apply of_single
  rintro (k|⟨k,j⟩)
  · have he : less (rate m B C V F n) ε (.inl k : Idx Z J) =
        allRate m B E+n*halfRate m C E Gal(E/F)-ε := if_neg hmain
    rw [he]
    exact primary_single σ m B C _ z u fl lower hI hδ hu (hn (.inl k))
      (fun v hv h a ha => (hs v hv h a ha).1 k) h.1
  · let i : Idx Z J := .inr (k,j)
    have hx : ∃ c, c ≠ 0 ∧ permitted m (target (F:=ℚ) σ) (V j) R.S
        (less (rate m B C V F n) ε i) D c := by
      unfold less
      split
      · exact ⟨1,one_ne_zero,ordinary_zero σ m (V j) _ _⟩
      · exact h.2 j
    obtain ⟨c,hc,hc'⟩ := hx
    exact ordinary_single σ m (V j) z u lower hI hδ (W i) (hn i)
      (fun v hv h a ha => (hs v hv h a ha).2 k j) hc hc'

end Panel
end
end Erdos137.Taps
#print axioms Erdos137.Taps.Panel.together

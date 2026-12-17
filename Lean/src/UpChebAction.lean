import UpChebCases
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open Erdos137.Scalar Erdos137.Up Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F E] [Algebra K E]
  {I : Type} [Fintype I] [DecidableEq I] (σ : Gal(E/ℚ)) (v : FinPlace E)

open NeutralSubstitution (cooling denominators mem_denominators prime_pos prime_log_pos)
open Erdos137.PrimeSplit
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
    [IsGalois ℚ E] [Profiles] {κ a δ : ℝ} (hk : 0 < κ)
    {D B₀ : Band} {L : ScaledModel v κ} [L.WindowLaws]
    (N : Test E A) {t : ℝ} (m : Mesh t)
    (B : Gal(E/ℚ) → ↥m.s → ℕ) (C : ↥m.s → ℕ)
    {n : ℕ} (Y : Bundle E (Fin (n+1)) A)
    (z : Fin 2 → 𝓞 E) (u : E)

def normal (F : Type) [Field F] [NumberField F] [Algebra F E] (v : FinPlace E)
    (z : Fin 2 → 𝓞 E) (u : E) :=
  v.abv (discr E) = 1 ∧ unitMark F v z ∧
  ∀ σ : Gal(E/ℚ), ∀ g : Gal(E/F), v.abv (σ (g.symm u)) ≤ 1

theorem almost (F : Type) [Field F] [NumberField F] [Algebra F E]
    (z : Fin 2 → 𝓞 E) (u : E) (hz : (z 0:E) ≠ 0) :
    ∀ᶠ v in cofinite, normal F v z u := by
  have h₁ : ∀ᶠ v in cofinite, unitMark F v z := by
    refine eventually_all.mpr fun σ => eventually_all.mpr fun g =>
      Place.eventually_iff_fin.mp (Place.eventually_one ?_)
    exact (map_ne_zero σ).mpr ((map_ne_zero g.symm).mpr hz)
  have h₂ : ∀ᶠ v : FinPlace E in cofinite, ∀ σ : Gal(E/ℚ), ∀ g : Gal(E/F),
      v.abv (σ (g.symm u)) ≤ 1 := by
    refine eventually_all.mpr fun σ => eventually_all.mpr fun g => ?_
    by_cases he : u = 0
    · simp [he]
    refine (Place.eventually_iff_fin.mp (Place.eventually_one
      ((map_ne_zero σ).mpr ((map_ne_zero g.symm).mpr he)))).mono fun v hv => le_of_eq hv
  exact Erdos364.Relative.Neutral.discr_unit.and (h₁.and h₂)

def ordinary (hk : 0 < κ) (a δ : ℝ) (B : Gal(E/ℚ) → ↥m.s → ℕ)
    (Y : Bundle E I A) (N : Test E A) (g : Gal(E/ℚ)) (l : ↥m.s) :=
  B g l * δ ≤ 2 ∧ sends v hk a (m.band l) Y N g 1 (fun _ => B g l)

def active (hk : 0 < κ) (a δ : ℝ) (B : Gal(E/ℚ) → ↥m.s → ℕ)
    (C : ↥m.s → ℕ) (Y : Bundle E (Fin (n+1)) A)
    (z : Fin 2 → 𝓞 E) (N : Test E A) (g : Gal(E/F)) (l : ↥m.s) :=
  (∀ j, indexOrder m B C n g l j * δ ≤ 2) ∧
  sends v hk a (m.band l) Y N (g.restrictScalars ℚ) (rho n (integralMark g z))
    (indexOrder m B C n g l)

theorem simple (lower : Jets.Lower E) (hI : ∀ i, m.band i ≤ B₀)
    (hδ : 0 < δ) (hu : v.abv (discr E) = 1)
    (ha : a = cooling B₀ δ v.resPrime)
    (Y : Bundle E I A) (hn : receives v hk a Y N)
    (g : Gal(E/ℚ)) (l : ↥m.s) (hg : frob v = target (F:=ℚ) σ g)
    (hr : inRange (m.band l) D v.resPrime)
    (hs : ordinary v m hk a δ B Y N g l)
    {U : Matrix I I E} (hU : ∀ i j, v.abv (U i j) ≤ exp (B g l * log v.resPrime.val)) :
    Family.point Y σ D U N a L hk := by
  refine lane σ v hk Y N lower (hI l) hδ hu (hit hr) ha hn g 1
    (fun _ => B g l) hg (fun _ => hs.1) hs.2 ⟨U,?_,hU⟩
  rw [conjugate_one,Matrix.mul_one]

end
end Erdos137.Taps
#print axioms Erdos137.Taps.almost
#print axioms Erdos137.Taps.simple

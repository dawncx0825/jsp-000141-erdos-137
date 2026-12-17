import UpChebAction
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

def loaded (F : Type) [Field F] [NumberField F] [Algebra F E]
    (v : FinPlace E) (a δ : ℝ) (hk : 0 < κ) (N : Test E A)
    (m : Mesh t) (B : Gal(E/ℚ) → ↥m.s → ℕ) (C : ↥m.s → ℕ)
    (Y : Bundle E (Fin (n+1)) A) (z : Fin 2 → 𝓞 E) :=
  (∀ g : Gal(E/ℚ), (¬ ∃ h : Gal(E/F), h.restrictScalars ℚ = g) →
    ∀ l, ordinary v m hk a δ B Y N g l) ∧
  (∀ (g : Gal(E/F)) l, active v m hk a δ B C Y z N g l)

theorem action (lower : Jets.Lower E) (hI : ∀ i, m.band i ≤ B₀)
    (hδ : 0 < δ) (hu : (z 1:E) = (z 0:E)*u)
    (hn : receives v hk a Y N)
    (hs : v.resPrime ∈ denominators B₀ D →
      normal F v z u ∧ a = cooling B₀ δ v.resPrime ∧ loaded F v a δ hk N m B C Y z)
    {U : Matrix (Fin (n+1)) (Fin (n+1)) E}
    (hU : hot σ m C B (fun g : Gal(E/F) => σ (g.symm u)) D n v U) :
    Family.point Y σ D U N a L hk := by
  have specific (g : Gal(E/F)) (l : ↥m.s)
      (hg : frob v = target σ g) (hl : inRange (m.band l) D v.resPrime)
      (h : ∃ P : Matrix (Fin (n+1)) (Fin (n+1)) E,
        U = P * rho n !![1,σ (g.symm u);0,1] ∧ ∀ i j, v.abv (P i j) ≤
          exp (((B (g.restrictScalars ℚ) l:ℝ) + j.val*C l)*log v.resPrime.val)) :
      Family.point Y σ D U N a L hk := by
    obtain ⟨hu',ha,hq⟩ := hs (span_hit (hI l) (hit hl))
    have hq' := hq.2 g l
    exact lane σ v hk Y N lower (hI l) hδ hu'.1 (hit hl) ha hn (g.restrictScalars ℚ)
      _ _ hg hq'.1 hq'.2 (selected σ v m B C z u hu'.2.1 hu g l h)
  rcases hU with h|⟨g,l,hg,hl,h⟩|⟨g,l,hg,hl,_,h⟩
  · exact idle σ v hk Y N hn h
  · obtain ⟨hu',ha,hq⟩ := hs (span_hit (hI l) (hit hl))
    by_cases h' : ∃ x : Gal(E/F), x.restrictScalars ℚ = g
    · obtain ⟨x,rfl⟩ := h'
      exact specific x l hg hl (uniformly σ v m B C u x l (hu'.2.2 σ x) h)
    · exact simple σ v hk N m B lower hI hδ hu'.1 ha Y hn g l hg hl (hq.1 g h' l) h
  · exact specific g l hg hl h

end
end Erdos137.Taps
#print axioms Erdos137.Taps.action

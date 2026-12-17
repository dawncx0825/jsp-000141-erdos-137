import UpChebPrimary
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

theorem diag_bound {c : E} {f : AbsoluteValue E ℝ} {r : ℝ} (h : f c ≤ r)
    (i j : I) : f (Matrix.diagonal (fun _ : I => c) i j) ≤ r := by
  by_cases hi : i = j
  · subst j
    simpa using h
  rw [Matrix.diagonal_apply_ne _ hi,map_zero]
  exact (f.nonneg _).trans h

theorem ordinary_single (lower : Jets.Lower E)
    (hI : ∀ i, m.band i ≤ B₀) (hδ : 0 < δ)
    (Y : Bundle E I R.env) (hn : gets Y)
    (hs : ∀ v ∉ R.S, normal F v z u → ∀ a, a ∈ Set.Ioc (0:ℝ) 1 →
      ∀ g l, ordinary v m R.κ_pos a δ B Y (R.neutral.scale a) g l)
    {c : E} (hc : c ≠ 0)
    (h : permitted m (target (F:=ℚ) σ) B R.S d D c) :
    Family.single Y (fun _ => 1) (fun _ _ => 0)
      B₀ δ (fun v => normal F v z u) d σ D := by
  let U := Matrix.diagonal (fun _ : I => c)
  refine ⟨U,by simp [U,Matrix.det_diagonal,hc],?_,?_,?_⟩
  · intro v i j
    exact diag_bound (f:=(Place.inf v).abv) (h.2.2 v D.hi D.lt.le le_rfl) i j
  · intro v hv
    refine ⟨U,by rw [conjugate_one,Matrix.mul_one],fun i j _ _ _ => ?_⟩
    rw [mul_zero,exp_zero]
    exact diag_bound (h.1 v hv) i j
  · intro v hv a ha hh L _
    rcases h.2.1 v hv with h|⟨g,l,hg,hl,h⟩
    · exact idle σ v R.κ_pos Y _ (hn v a) (diag_bound h)
    obtain ⟨h₁,h₂⟩ := hh (span_hit (hI l) (hit hl))
    exact simple σ v R.κ_pos _ m B lower hI hδ h₁.1 h₂ Y (hn v a) g l hg hl
      (hs v hv h₁ a ⟨h₂ ▸ cooling_pos hδ,ha.2⟩ g l) (diag_bound h)

theorem ordinary_zero (S : Finset (FinPlace E)) (D : Band) :
    permitted m (target (F:=ℚ) σ) B S 0 D 1 := by
  refine ⟨fun _ _ => by simp,fun _ _ => Or.inl (by simp),fun _ _ _ _ => by simp⟩

end
end Erdos137.Taps
#print axioms Erdos137.Taps.ordinary_single
#print axioms Erdos137.Taps.ordinary_zero

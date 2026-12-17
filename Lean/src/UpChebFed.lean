import UpChebRouted
namespace Erdos137.Taps.Panel
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Erdos137.Scalar.Frame.Clear
open scoped Classical
noncomputable section
variable {F E I J : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] [IsGalois ℚ E] (hF : Module.finrank ℚ F = 2)
  {t : ℝ} (m : Mesh t) (N X : ℕ)
  [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
  (M : I → Coordinates (2*N) J → 𝓞 E) (o : Option J → ℕ)
  (q : Gal(E/ℚ) → ↥m.s → I → ℕ) (z : Fin 2 → 𝓞 E)
  (V : J → Gal(E/ℚ) → ↥m.s → ℕ)


open Cone
attribute [local instance] Reading.finite Reading.nonempty
variable [Profiles] {R : Reading E} {Z : Type} [Fintype Z]
  (W : ∀ i : Idx Z J, Bundle E (Fin (rank (2*N) i)) R.env)
  (Φ : Z → (I ⊕ Coordinates (2*N) J → 𝓞 E) →ₗ[𝓞 E] (R.X → 𝓞 E))
  (v : FinPlace E) (a δ : ℝ)

def wired : Prop :=
  (∀ k : Z, tracks (W (.inl k)) Sum.inl (Φ k)) ∧
   ∀ k j, tracks (W (.inr (k,j))) (fun _ => .inr j) (Φ k)

def staged : Prop :=
  (∀ k g l, readyAt M (o ∘ part) (q g l) (W (.inl k)) (Φ k) v R.κ_pos a
    (m.band l) (R.neutral.scale a) g (o none)) ∧
  ∀ k j g l, readyAt M (o ∘ part) (q g l) (W (.inr (k,j))) (Φ k) v R.κ_pos a
    (m.band l) (R.neutral.scale a) g (o (some j))

def short : Prop :=
  (∀ (g : Gal(E/ℚ)) l i, (bySlot hF m N X g l i:ℝ)*δ ≤ 2) ∧
  ∀ j g l, (V j g l:ℝ)*δ ≤ 2

set_option maxHeartbeats 1200000 in
theorem fed_of_routed (hz : (z 0:E) ≠ 0) (hr : routed hF m N X M o q z V)
    (hw : wired N W Φ) (hv : regular M v) (ha : 0 ≤ a)
    (hs : staged m N M o q W Φ v a) (hδ : short hF m N X V δ) :
    fed m (offset hF m N X E) (stair m X) z V W F v a δ := by
  constructor
  · intro k
    constructor
    · intro g hg l
      constructor
      · exact hδ.1 g l 0
      refine sends_of_scope M (o ∘ part) (q g l) (W (.inl k)) Sum.inl (Φ k)
        v R.κ_pos a _ _ g _ hv ha (hw.1 k) (hs.1 k g l) _ _ ?_
      intro i hi
      erw [projected_main (n:=2*N) (J:=J)]
      exact flat hF m N X M o q z V hz hr g hg l hi i
    · intro g l
      constructor
      · intro i
        have he : (baseEquiv hF).symm (g.restrictScalars ℚ) = (g,true) := by
          rw [← baseEquiv_true hF,Equiv.symm_apply_apply]
        have hh := hδ.1 (g.restrictScalars ℚ) l i
        simp only [bySlot,he,selected_true hF m N X g l i] at hh
        exact hh
      refine sends_of_scope M (o ∘ part) (q (g.restrictScalars ℚ) l) (W (.inl k)) Sum.inl
        (Φ k) v R.κ_pos a _ _ _ _ hv ha (hw.1 k) (hs.1 k _ l) _ _ ?_
      intro i hi
      erw [projected_main (n:=2*N) (J:=J)]
      exact tilted hF m N X M o q z V hr g l i hi
  · intro k j g l
    refine ⟨hδ.2 j g l,?_⟩
    refine sends_of_scope M (o ∘ part) (q g l) (W (.inr (k,j))) (fun _ => .inr j)
      (Φ k) v R.κ_pos a _ _ _ _ hv ha (hw.2 k j) (hs.2 k j g l) _ _ ?_
    intro i hi
    rw [projected_unit]
    exact (hr g l).2 j hi

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.fed_of_routed

import UpChebFed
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



theorem common_band : ∃ D : OAI.NumberTheory.Beal.Band, ∀ i, m.band i ≤ D := by
  have ht := (m.lt 1 m.start).trans_le (m.top 1 m.start)
  exact ⟨⟨1,t,zero_lt_one,ht⟩,fun i =>
    OAI.NumberTheory.Beal.Band.le_iff.mpr ⟨m.ge _ i.property,m.top _ i.property⟩⟩

theorem short_exists : ∃ δ : ℝ, 0 < δ ∧ short hF m N X V δ := by
  let f : (Gal(E/ℚ) × ↥m.s × Fin (2*N+1)) → ℝ := fun i => bySlot hF m N X i.1 i.2.1 i.2.2
  let g : (J × Gal(E/ℚ) × ↥m.s) → ℝ := fun i => V i.1 i.2.1 i.2.2
  obtain ⟨C,hc⟩ := ((Set.finite_range f).union (Set.finite_range g)).bddAbove
  have h : 0 < max 1 C := zero_lt_one.trans_le (le_max_left ..)
  have hh (x : ℝ) (hx : x ∈ Set.range f ∪ Set.range g) : x*(max 1 C)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv]
    exact ((div_le_one h).mpr ((hc hx).trans (le_max_right ..))).trans one_le_two
  exact ⟨_,inv_pos.mpr h,fun σ l i => hh _ (Or.inl ⟨(σ,l,i),rfl⟩),
    fun j σ l => hh _ (Or.inr ⟨(j,σ,l),rfl⟩)⟩

end
end Erdos137.Taps.Panel
#print axioms Erdos137.Taps.Panel.short_exists
#print axioms Erdos137.Taps.Panel.common_band

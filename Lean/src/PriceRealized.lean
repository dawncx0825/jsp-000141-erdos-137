import PriceRefill

namespace Erdos137.Relative
open NumberField Module Real Finset Erdos364.Relative
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois ℚ E] {v : FinPlace E} {D : LocalPair F E v.resPrime}
  {z : Fin 2 → 𝓞 E} {f : Flag F} (S : Selected v D z f)
  [LinearOrder (Branch E ((emb v 1).comp (algebraMap F E)))]
  [FiniteDimensional F E] {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2)

/- The mixed minors followed by actual scalar increases of the mean order
realize the rate plus the whole mean contact. -/
include hr hF in
theorem Selected.realized (n : ℕ) (he : Even n) {L : ℕ} (hl : 3 ≤ L)
    {Z : ℝ} (hz : 9 ≤ Z) (t ε : ℝ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ (w : ℝ) (χ : ℂ_[v.resPrime]) (B : ∀ m, Wave S χ w m)
      (X : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 0)
      (Y : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 1)
      (R : Price.Refill v hl F Z n t),
      f.w/t < w ∧ w < f.w/t+ε ∧ ‖χ‖ = exp (-w) ∧
      S.rate n t (f.w/t) + ((n:ℝ)+1)*Price.meanContact v Z n t D.Q L - ε ≤
        (∑ m ∈ range 4, bandRaw B t m (X m) (Y m) n) + ((n:ℝ)+1)*R.cost D.Q := by
  obtain ⟨w,χ,B,X,Y,hw,hw',hχ,hv⟩ := S.real_minors hr hF n t ε ht hε
  obtain ⟨R,hR⟩ := Price.refill_price v D hl Z n t he hz ht
  refine ⟨w,χ,B,X,Y,R,hw,hw',hχ,?_⟩
  rw [raw_all,hR]
  linarith only [hv]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.Selected.realized

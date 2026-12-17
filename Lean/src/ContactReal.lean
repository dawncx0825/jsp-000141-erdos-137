import ContactApprox
import ContactGlobal

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module Scalar
open OAI.NumberTheory.Transcendence.Arith MeasureTheory
open scoped Classical
noncomputable section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : FinPlace E} {D : LocalPair F E v.resPrime}
  {z : Fin 2 → 𝓞 E} {f : Flag F} (S : Selected v D z f)

theorem Selected.rate_integral (n : ℕ) :
    (∫ t in (1/(v.resPrime.val:ℝ))..1, S.rate n t (f.w/t)) = S.net n := by
  rw [← S.integral_eq]
  unfold rate
  apply intervalIntegral.integral_finsetSum
  intro m _
  simp_rw [S.charge_eq]
  have hp : (0:ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.prop.pos
  exact ((((S.headRate_int n m).comp_div (pow_pos hp m).ne').const_mul _).sub
    (((older_int m).const_mul _).div_const _)).intervalIntegrable

variable [LinearOrder (Branch E ((emb v 1).comp (algebraMap F E)))]
  [FiniteDimensional F E] [IsGalois ℚ E] {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2)

include hr hF in
theorem Selected.real_minors (n : ℕ) (t ε : ℝ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ (w : ℝ) (χ : ℂ_[v.resPrime]) (B : ∀ m, Wave S χ w m)
      (X : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 0)
      (Y : ∀ m σ, FullTurn (B m).B D.A (activePast B t m) σ 1),
      f.w/t < w ∧ w < f.w/t+ε ∧ ‖χ‖ = exp (-w) ∧
      S.rate n t (f.w/t) - ε ≤ ∑ m ∈ range 4, bandMinors B t m (X m) (Y m) n := by
  obtain ⟨w,hw,hw',hl,χ,⟨B⟩,hχ⟩ := S.nearby n t ε ht hε
  let X := fun m σ => Classical.choice (fullTurn_exists (B m).B D.A (activePast B t m) σ 0)
  let Y := fun m σ => Classical.choice (fullTurn_exists (B m).B D.A (activePast B t m) σ 1)
  exact ⟨w,χ,B,X,Y,hw,hw',hχ,hl.trans (sum_le_sum fun m _ =>
    band_lower B t m (X m) (Y m) hr hF n)⟩

end
end Erdos137.Relative
#print axioms Erdos137.Relative.Selected.rate_integral
#print axioms Erdos137.Relative.Selected.real_minors

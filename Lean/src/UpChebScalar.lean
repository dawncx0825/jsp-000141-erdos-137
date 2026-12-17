import UpChebBalance
import UpScalarPoles
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up
open scoped Topology Classical
noncomputable section

variable {E J : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype J] [Nonempty J] {b : ℝ} (m : Mesh b) (φ : J → Gal(E/ℚ))
    (A : J → ↥m.s → ℕ) (h : Distribution E) (hin : Function.Injective φ)

def allRate (E : Type) [Field E] [NumberField E] := ∑ j, nominal m E (A j)
def totalPole (ρ s : ℝ) :=
  weighted (chosen m φ ρ s) (poleLog (poleOrder m φ A ρ s))

include h hin in
theorem total_approx {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ ρ in 𝓝 1, 1 ≤ ρ → ∀ᶠ s : ℝ in atTop,
      (allRate m A E - ε) * s ≤ totalPole m φ A ρ s := by
  let M := (Fintype.card J:ℝ)
  have hm : 0 < M := by unfold M; positivity
  have hp := eventually_all.mpr fun j =>
    part_approx m φ A h hin j (div_pos he hm)
  filter_upwards [hp] with ρ ht
  intro hρ
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr fun j => ht j hρ] with s hs h'
  rw [← le_div_iff₀ hs,totalPole,← polePortion_sum _ _ (indexOf m φ ρ s),sum_div]
  have heq : ε = ∑ _j : J, ε / M := by
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_div_cancel_left₀ _ hm.ne']
  rw [allRate,heq,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  linarith [(abs_lt.mp (h' j)).1]

include h hin in
theorem scalar_at {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ ρ in 𝓝 1, 1 ≤ ρ → ∀ᶠ s : ℝ in atTop,
      ∃ z : E, z ≠ 0 ∧
        (∀ v : FinPlace E, v.abv z ≤ exp (if v ∈ chosen m φ ρ s then
          poleLog (poleOrder m φ A ρ s) v else 0)) ∧
        ∀ v : InfinitePlace E, v z ≤ exp (-((allRate m A E - ε)*s)) := by
  obtain ⟨C,hC⟩ := scalar_supply E
  filter_upwards [total_approx m φ A h hin (half_pos he)] with ρ hρ
  intro hr
  filter_upwards [hρ hr,(tendsto_id.const_mul_atTop (half_pos he)).eventually
    (eventually_ge_atTop C)] with s hs hc
  obtain ⟨z,hz,hv,hv'⟩ := hC (chosen m φ ρ s) (poleOrder m φ A ρ s)
  refine ⟨z,hz,hv,fun v => (hv' v).trans (exp_le_exp.mpr ?_)⟩
  unfold totalPole at hs
  change C ≤ ε/2*s at hc
  linarith

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.total_approx
#print axioms Erdos137.PrimeSplit.scalar_at

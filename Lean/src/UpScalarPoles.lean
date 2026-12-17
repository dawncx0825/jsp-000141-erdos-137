import UpLattice
namespace Erdos137.PrimeSplit
open NumberField Filter Real Finset Erdos137.Up
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open NeutralSubstitution (Row Box finitePart finitePart_mean prime_pos)
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E]
    (T : Finset (FinPlace E)) (n : FinPlace E → ℕ)

def scalarBox (v : FinPlace E) : Box E :=
  ⟨Pi.basisFun E _,fun _ => if v ∈ T then poleLog n v else 0⟩

theorem scalar_exact (v : FinPlace E) : (scalarBox T n v).Exact v := by
  intro i
  by_cases hv : v ∈ T
  · refine ⟨((v.resPrime.val:E)⁻¹)^(n v),?_⟩
    simp [scalarBox,hv,poleLog,v.abv_resPrime,exp_nat_mul,exp_log (prime_pos _)]
  · exact ⟨1,by simp [scalarBox,hv]⟩

theorem scalar_entry {v : FinPlace E} {x : Row E} (h : (scalarBox T n v).Contains v x)
    (i : Fin 2) : v.abv (x i) ≤ exp (if v ∈ T then poleLog n v else 0) := by
  obtain ⟨c,hc,rfl⟩ := h
  simpa [scalarBox,Pi.single_apply] using hc i

theorem scalar_supply (E : Type) [Field E] [NumberField E] :
    ∃ C : ℝ, ∀ (T : Finset (FinPlace E)) (n : FinPlace E → ℕ),
      ∃ z : E, z ≠ 0 ∧ (∀ v : FinPlace E, v.abv z ≤ exp (if v ∈ T then poleLog n v else 0)) ∧
        ∀ v : InfinitePlace E, v z ≤ exp (C - weighted T (poleLog n)) := by
  obtain ⟨C,hC⟩ := Box.minkowski (∅ : Set (FinPlace E)) Set.finite_empty
  refine ⟨C,?_⟩
  intro T n
  have hs : ∀ᶠ v in cofinite, scalarBox T n v = Box.std := by
    filter_upwards [T.finite_toSet.eventually_cofinite_notMem] with v hv
    simp [scalarBox,Box.std,show v ∉ T from hv]
    <;> rfl
  have hu (v : FinPlace E) : (scalarBox T n v).UnitDet v := Box.unitDet_std v
  have hm := finitePart_mean T (fun v => 2 * poleLog n v)
  have hv (v : FinPlace E) : finitePart T (fun u => 2 * poleLog n u) (.fin v) ≤
      (scalarBox T n v).vol := by
    by_cases h : v ∈ T <;> simp [finitePart,scalarBox,Box.vol,h,Fin.sum_univ_two,two_mul]
  obtain ⟨x,hx,hf,ha⟩ := hC _ hs hu (fun v _ => scalar_exact T n v) hm hv (fun _ => le_rfl)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  refine ⟨x i,hi,fun v => scalar_entry T n (hf v) i,fun v => ?_⟩
  have he : (∑ v ∈ T, v.place.weight * (2 * poleLog n v)) = 2 * weighted T (poleLog n) := by
    rw [weighted,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simpa only [he,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using ha v i

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.scalar_supply

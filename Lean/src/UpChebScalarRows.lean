import UpChebScalar
import UpChebLaw
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up
open NeutralSubstitution (logBand logBand_hi)
open scoped Topology Classical
noncomputable section

variable {E J : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    [Fintype J] [Nonempty J] {b : ℝ} (m : Mesh b) (φ : J → Gal(E/ℚ))
    (A : J → ↥m.s → ℕ) (S : Finset (FinPlace E))
    (h : Distribution E) (hin : Function.Injective φ)

def permitted (d : ℝ) (D : Band) (z : E) : Prop :=
  (∀ v ∈ S, v.abv z ≤ 1) ∧
  (∀ v ∉ S, v.abv z ≤ 1 ∨ ∃ (j : J) (i : ↥m.s), frob v = φ j ∧
    inRange (m.band i) D v.resPrime ∧ v.abv z ≤ exp (A j i * log v.resPrime.val)) ∧
  ∀ v : InfinitePlace E, ∀ u, D.lo ≤ u → u ≤ D.hi → v z ≤ exp (-(d*u))

include h hin in
theorem scalar_bands {η : ℝ} (hη : 0 < η) :
    ∀ᶠ g : ℝ in 𝓝 0, ∀ hg : 0 < g, ∀ᶠ t : ℝ in atTop,
      ∃ z, z ≠ 0 ∧ permitted m φ A S (allRate m A E-η) (logBand hg t) z := by
  have ht : Tendsto exp (𝓝 0) (𝓝 1) := by simpa using Real.continuous_exp.tendsto 0
  have hc : ∀ᶠ g : ℝ in 𝓝 0, (allRate m A E-η)*(exp g-1) ≤ η-η/2 :=
    ((ht.sub_const 1).const_mul _).eventually (ge_mem_nhds (by simp; linarith))
  filter_upwards [hc, ht.eventually (scalar_at m φ A h hin (half_pos hη))] with g hcost hg
  intro hg'
  have hρ := one_le_exp_iff.mpr hg'.le
  have haway := all_large m φ (exp_pos g) S.finite_toSet.eventually_cofinite_notMem
  filter_upwards [tendsto_exp_atTop.eventually haway,tendsto_exp_atTop.eventually (hg hρ)]
    with t ht' hz
  obtain ⟨z,hz,hf,ha⟩ := hz
  refine ⟨z,hz,?_,?_,?_⟩
  · intro v hv
    have hn : v ∉ chosen m φ (exp g) (exp t) := fun h => ht' _ h hv
    simpa only [ite_eq_right hn,exp_zero] using hf v
  · intro v _
    by_cases hv : v ∈ chosen m φ (exp g) (exp t)
    · right
      have hu := hf v
      rw [ite_eq_left hv] at hu
      obtain ⟨⟨j,i⟩,_,hi⟩ := mem_biUnion.mp hv
      obtain ⟨hp,hg⟩ := (selected_iff ..).mp hi
      have he := assigns m φ (exp g) (exp t) hin hρ (exp_pos t) hi
      refine ⟨j,i,hg,?_,?_⟩
      · rw [inRange,logBand_hi,mul_comm (exp g)]
        exact (cut_iff _ (exp_pos g) (exp_pos t) _).mp hp
      · simpa only [poleLog,poleOrder,indexOf,he] using hu
    exact Or.inl (by simpa only [ite_eq_right hv,exp_zero] using hf v)
  · intro v u hl hu
    rw [logBand_hi,mul_comm (exp g)] at hu
    exact (ha v).trans (arch_allowed (exp_pos t) hl hu (half_le_self hη.le) hcost)

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.scalar_bands

module
public import OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev.CyclicPreimages
public import OAI.NumberTheory.Transcendence.Arith.Place.QBot
public import OAI.NumberTheory.Transcendence.Arith.Prime.Tauberian
import all OAI.NumberTheory.Transcendence.PeriodRelations.Frobenius.Chebotarev.CyclicPreimages
import all OAI.NumberTheory.Transcendence.Arith.Prime.CyclicDensity
import all OAI.NumberTheory.Transcendence.Arith.Prime.PrimeIdeal
/- Specialization of OpenAI math d8a83e95, Frobenius.Chebotarev.hasMean_pairs,
   to the rational base field. -/
@[expose] public section
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.Prime.PIT
open PeriodRelations.Frobenius Filter Finset
open scoped Classical
noncomputable section
local notation "B" => (⊥ : IntermediateField ℚ ℂ)
variable {G : Type} [Group G] [Fintype G] (q : GK B →* G)
    (sur : Function.Surjective q) (ho : IsOpen (q.ker : Set (GK B)))
    (fr : FinPlace B → GK B) (hf : ∀ v, fr v ∈ Frobs v)

private theorem one_fiber (p : Nat.Primes) :
    ones B p = {FinPlace.botEquiv.symm p} := by
  ext v
  have h : v.f = 1 := (mul_eq_one.mp (v.deg_one finrank_QBot)).2
  rw [Chebotarev.mem_ones,mem_singleton,← FinPlace.botEquiv.apply_eq_iff_eq,
    FinPlace.botEquiv.apply_symm_apply,FinPlace.botEquiv_apply]
  simp [h]

private theorem pair_count (a : G) (p : Nat.Primes) :
    (Chebotarev.pairs q fr a p).card =
      (univ.filter fun x : G => x⁻¹ * q (fr (FinPlace.botEquiv.symm p)) * x = a).card := by
  refine Finset.card_bij (fun z _ => z.2) ?_ ?_ ?_
  · rintro ⟨v,x⟩ hv
    obtain ⟨h,hx⟩ := (Chebotarev.mem_pairs q fr a p v x).mp hv
    rw [one_fiber,mem_singleton] at h
    subst v
    exact mem_filter.mpr ⟨mem_univ _,hx⟩
  · rintro ⟨v,x⟩ hv ⟨w,y⟩ hw he
    have h₁ := ((Chebotarev.mem_pairs q fr a p v x).mp hv).1
    have h₂ := ((Chebotarev.mem_pairs q fr a p w y).mp hw).1
    rw [one_fiber,mem_singleton] at h₁ h₂
    exact Prod.ext (h₁.trans h₂.symm) he
  · intro x hx
    refine ⟨(FinPlace.botEquiv.symm p,x),(Chebotarev.mem_pairs ..).mpr ⟨?_,(mem_filter.mp hx).2⟩,rfl⟩
    rw [one_fiber]
    exact mem_singleton_self _

include sur ho hf in
theorem twisted_mean [CFT.Reciprocity] [Thesis.LTheory.{0}] (a : G)
    (m : Nat.Primes → ℝ)
    (h : ∀ᶠ p in cofinite, m p =
      ((univ.filter fun x : G => x⁻¹ * q (fr (FinPlace.botEquiv.symm p)) * x = a).card : ℝ) /
        Fintype.card G) : HasMean m (1/(Fintype.card G:ℝ)) := by
  have hm := (Chebotarev.hasMean_pairs q sur ho fr hf a).const_mul (1/(Fintype.card G:ℝ))
  rw [mul_one] at hm
  refine HasMean.congr hm ?_
  filter_upwards [h] with p hp
  rw [pair_count,hp]
  ring

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.twisted_mean

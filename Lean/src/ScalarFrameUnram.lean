import ScalarFrameTile
import PriceCapacity

/- Unramified additivity for arbitrary order up to half the frame precision.
Adapted from OpenAI math d8a83e95, JetBounds/Separation.lean (Apache 2.0). -/
namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) (I : Sector) {m j : ℕ} (hu : ‖(discr K : ℂ_[p])‖ = 1)
  (hm : m ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : 2*j ≤ b.n)
include hu hm hj₀ hj

theorem all_unram (g : Strip b) :
    (T.joint I j univ (fun σ => (m,σ)) g).cap =
      ∑ σ, (T.jet I (m,σ) j g).cap := by
  obtain ⟨D, hd⟩ := g.exists_on
  let s := fun σ : K →+* ℂ_[p] => (m,σ)
  let c := fun _ : K →+* ℂ_[p] => j
  have hc : pairs P univ s c = 0 := by
    unfold pairs
    rw [sum_eq_zero,zero_div]
    refine fun σ _ => sum_eq_zero fun τ _ => ?_
    by_cases h : σ = τ
    · subst τ; simp [interaction,Prism.w]
    rw [interaction,Prism.w,P.contact_unram hu m h,Real.log_one]
    simp
  have hg : g.High D (pairs P univ s c) := by
    rw [hc]
    exact ⟨hd, fun r hr => mul_nonneg (D.mem_pos hr).le (g.nonneg _)⟩
  have ht := assembled_cap T I (S:=univ) (σ:=s) (m:=c)
    (fun _ _ => hm) (fun _ _ => hj) (fun _ _ => hj₀)
    (fun _ _ _ _ he => congrArg Prod.snd he) hg
  rw [hc,mul_zero,sub_zero,massOrder,sum_mul] at ht
  exact ht.trans (sum_congr rfl fun σ _ => (jet_cap T I (s:=(m,σ)) hm hj g).symm)

theorem slot_sum {α : Type} {S : Finset α}
    (σ : α → (K →+* ℂ_[p])) (g : α → Strip b)
    (A : α → BProbe L I T.X)
    (hle : ∀ i ∈ S, A i ≤ T.jet I (m,σ i) j (g i))
    (hd : (S : Set α).Pairwise fun i k => σ i = σ k → Disjoint (g i) (g k)) :
    (S.sup A).cap = ∑ i ∈ S, (A i).cap := by
  refine additive_fiberwise A σ (fun i => T.jet I (m,i) j (S.sup g))
    (fun i hi => (hle i hi).trans (T.jet_mono I _ _ (Finset.le_sup hi)))
    (all_unram T I hu hm hj₀ hj _) ?_
  refine fun _ => T.additive_split g A ?_ ?_
  · exact fun i hi => (hle i (mem_filter.mp hi).1).trans (T.jet_le I _ _ _)
  intro i hi k hk hik
  obtain ⟨him,hie⟩ := mem_filter.mp hi
  obtain ⟨hkm,hke⟩ := mem_filter.mp hk
  exact hd him hkm hik (hie.trans hke.symm)

end
end Erdos137.Scalar.Frame.Cold

import Erdos137.Delta
import Erdos137.Psi

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Classical BigOperators

namespace Erdos137.Beal
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def gain (q x : ℝ) := clip q x (1/2) + clip q x (3/2) + Real.log q*x

def cost (s : Input K) (i : ℤ) :=
  𝔼 σ : K →+* ℂ, (atIndex i 0 0 le_rfl le_rfl).fee (s.Xi σ)

def contribution (B : BlockData) (s : Input K) (q : ℝ) (p : ℕ) :=
  let i := B.j p
  primeMass B.a B.j p * (gain q (B.u i) - B.u i * cost s ((B.m : ℤ)-i))

theorem stripComparison (B : BlockData) (n : ℕ) (hn : (n:ℤ) ≠ 0)
    {d : ℕ} (pad : Fin d → Fin 2 → ℤ) (q : ℝ) (hq : 0 < q) (hu : q < 1)
    (hb : B.b = band q hq hu)
    (h : (blockInput K B n hn pad).Bound) :
    let s := blockInput K B n hn pad
    (∑ p ∈ (block B.a (B.m+1)).primeFactors, contribution B s q p) ≤
      B.b.width * (s.j - 2*Real.log n + 2*B.b.len + 4*theta B.b) := by
  let s := blockInput K B n hn pad
  let P := (block B.a (B.m+1)).primeFactors
  let f := contribution B s q
  let g := fun v : FinPlace K => v.place.weight * f v.resPrime.val
  let z := fun v : FinPlace K => 2*B.b.width * (v.place.weight * s.δ v)
  have hs : Function.support g ⊆ (above K P : Set (FinPlace K)) := by
    intro v hv
    change v ∈ above K P
    rw [memAbove]
    by_contra hn'
    apply hv
    have he := mass_off B.a B.m _ B.ha B.j (B.peak _).1 v.resPrime.property hn'
    simp [g,f,contribution,he]
  have hf : Function.HasFiniteSupport g := (above K P).finite_toSet.subset hs
  have hz : Function.HasFiniteSupport z := by
    have hh := (Place.hasFiniteSupport_log (n : K)).preimage
      (Place.fin_injective (K := K)).injOn
    apply hh.subset
    intro v hv
    by_contra he
    apply hv
    have he' : Real.log (v.abv (n:K)) = 0 := of_not_not he
    have e : s.δ v = -Real.log (v.abv (n:K)) := by
      change delta v (fun i => (intRow K (B.a+B.m) n i : K)) = _
      rw [intRow_val, pointDelta, Int.cast_natCast]
    simp [z,e,he']
  have hsum : (∑ᶠ v, (g v + z v)) =
      (∑ p ∈ P, f p) + 2*B.b.width * Real.log n := by
    rw [finsum_add_distrib hf hz, finsum_eq_sum_of_support_subset g hs,
      ← liftSum K P (fun _ hp => (Nat.mem_primeFactors.mp hp).1) f,
      ← deltaSum K B n hn pad, mul_finsum]
  have heq (v : FinPlace K) :
      v.place.weight * ((s.flag v).psi s.band + 2*s.band.width*s.δ v -
        (s.flag v).w*s.S v) = g v + z v := by
    have hpsi : (s.flag v).psi s.band =
        primeMass B.a B.j v.resPrime.val * gain q (B.u (B.j v.resPrime.val)) := by
      change (s.flag v).psi B.b = _
      rw [hb]
      exact psiClips (s.flag v) q _ hq hu rfl rfl
    rw [hpsi]
    change v.place.weight * (_ + 2*B.b.width*s.δ v -
      B.u (B.j v.resPrime.val)*primeMass B.a B.j v.resPrime.val *
      cost s ((B.m : ℤ)-B.j v.resPrime.val)) = _
    unfold g f contribution z
    dsimp only
    ring
  change s.Bound at h
  unfold Input.Bound at h
  rw [finsum_congr heq, hsum] at h
  change _ ≤ B.b.width * (s.j + 2*B.b.len + 4*theta B.b) at h
  change (∑ p ∈ P, f p) ≤ B.b.width * (s.j - 2*Real.log n + 2*B.b.len + 4*theta B.b)
  linarith

end
end Erdos137.Beal

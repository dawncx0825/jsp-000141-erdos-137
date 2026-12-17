import ScalarFramePrefixBlock

namespace Erdos137.Scalar.Frame.Polar
open Finset NumberField Erdos137.Price Erdos137.Up
open scoped Classical BigOperators
noncomputable section
variable {K I J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {n : ℕ} (M : I → Coordinates n J → 𝓞 K) (o : Option J → ℕ)
  (S : (K →+* ℂ) → I ⊕ Coordinates n J → ℝ)
  {t : ℝ} (m : Mesh t) (q : Gal(K/ℚ) → ↥m.s → I → ℕ)

def stepLog (b : Option J) (σ : K →+* ℂ) :=
  prefixLog M o S σ (blockDepth I n o (o b + 1)) -
  prefixLog M o S σ (blockDepth I n o (o b))

theorem block_price [OAI.NumberTheory.Beal.Profiles] (ho : Function.Injective o)
    (ν : FeeIndex I n J → (K →+* ℂ) → ℝ)
    (hpos : ∀ i σ, 0 < ν i σ)
    (hfront : ∀ σ l, prefixLog M o S σ l =
      ∑ i : Reverse.Before (Fintype.card (I ⊕ Coordinates n J)) l, Real.log (ν i.val σ))
    {k : ℕ} (hk : 0 < k) {G : ℝ} (hnoise : ∀ i σ, G * k ≤ ν i σ)
    (N : ℕ) (b : Option J) :
    onBlock o b (fun i => (∑ σ, (chargeWidth k G (ν i σ)+7)) - serialWeight m M o q N i) =
      (∑ σ, (stepLog M o S b σ + blockSize n b * (Real.log 2 + 7 - Real.log k))) -
        pureBeta m N o (coeRows M) q b := by
  unfold onBlock
  trans (∑ σ, ∑ i, if atBlock I n o b i then chargeWidth k G (ν i σ)+7 else 0) -
    ∑ i, if atBlock I n o b i then serialWeight m M o q N i else 0
  · rw [sum_comm, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by
      by_cases e : atBlock I n o b i
      · simp only [if_pos e]
      · simp only [if_neg e,sum_const_zero,sub_zero]
  refine congrArg₂ (· - ·) (sum_congr rfl fun σ _ => ?_) (serial_block m M o q N b)
  have hh : onBlock o b (fun i => Real.log (ν i σ)) = stepLog M o S b σ :=
    prefix_block (pureKey I n o) (fun i => Real.log (ν i σ)) _ (hfront σ) (o b+1)
  rw [← hh,← block_count I n o ho b, onBlock, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [chargeWidth_eq hk (hpos i σ) (hnoise i σ)]
  by_cases e : atBlock I n o b i <;> simp only [atBlock] at e ⊢ <;> simp [e] <;> ring

end
end Erdos137.Scalar.Frame.Polar

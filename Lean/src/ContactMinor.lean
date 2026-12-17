import ContactLift

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Scalar
open scoped Classical
noncomputable section

/-- The relative layer contribution after removing the common mean and the
denominator of the cleared row. The lower-left coefficient is arbitrary. -/
def discounted {K : Type*} [NormedField K] (n : ℕ) (L : ℝ) (a c t : K) :=
  (∑ h ∈ range n, price (layer n h a c (t/a)).det)
    - ((n:ℝ)+1)*(n/2:ℝ)^2*price t - index n * L

theorem discounted_eq {K : Type*} [NormedField K] (n : ℕ) (L : ℝ) (a c t : K)
    (ha : a ≠ 0) (ht : t ≠ 0) :
    discounted n L a c t = index n*(price a - L - price t/2) := by
  rw [discounted,price_step n ha (div_ne_zero ht ha),mul_div_cancel₀ _ ha]
  ring

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  (Q : Prism p E) {φ : F →+* ℂ_[p]} {ι : F →+* E} (m : ℕ)

def priorProduct (σ : fiber ι φ) (S : Finset (fiber ι φ)) :=
  ∏ τ ∈ S, Q.ev (m,σ.val) (Q.eta (m,τ.val))

theorem priorProduct_ne (σ : fiber ι φ) {S : Finset (fiber ι φ)} (hs : σ ∉ S) :
    priorProduct Q m σ S ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun τ hτ => Q.ev_eta_ne (fun e =>
    hs ((Subtype.ext (congrArg Prod.snd e.symm) : τ = σ) ▸ hτ)))

theorem priorProduct_price (σ : fiber ι φ) {S : Finset (fiber ι φ)} (hs : σ ∉ S) :
    price (priorProduct Q m σ S) = liftCut Q m σ S := by
  have hn := priorProduct_ne Q m σ hs
  unfold priorProduct at hn
  rw [price,priorProduct,norm_prod,log_prod]
  · simp only [liftCut,price,sum_neg_distrib]
  · exact fun τ hτ => norm_ne_zero_iff.mpr (prod_ne_zero_iff.mp hn τ hτ)

end
end Erdos137.Relative
#print axioms Erdos137.Relative.discounted_eq

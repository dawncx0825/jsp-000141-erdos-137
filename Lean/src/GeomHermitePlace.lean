import GeomHermiteArch
import GeomHermiteCold

/- S §A.4 to the finite comparison. The marker weights are kept
   in state one and removed only in the second state. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset Newton NumberField Real
open scoped BigOperators

variable {A X I K : Type} [Field A] [CharZero A] [Field K] [NumberField K]
  [Fintype I] [Fintype X] [Nonempty X] {ι : I → Type} [∀ i, Fintype (ι i)]
  {R : Wired A X ι} {j : K →+* A} {S : Gauss.System j}

def fee {I : Type} (C ε : ℝ) (b : ℕ) (_ : I) (k : ℕ) :=
  ε * pen (exp (-2*C)) b k

omit [Fintype I] in
theorem fee_mono {C ε : ℝ} (hε : 0 ≤ ε) {b : ℕ} (hb : 0 < b) (i : I) :
    Monotone (fee C ε b i) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pen_mono _ (by exact_mod_cast hb) h) hε

omit [CharZero A] [Nonempty X] [Fintype I] [Fintype X] [∀ i, Fintype (ι i)] in
theorem marker_norm {t q C ε : ℝ} {b : ℕ} (ht : 0 < t) (he : q*ε = t*b)
    (w : ∀ i, ι i → ℝ)
    (w₁ r : Option (Var X ι) → ℝ)
    (hr : t • r = w₁ - fill (extend X w (fee C ε b)) +
      q • fill (extend X w 0 - extend X w (fee C ε b)))
    (hw : ∀ i k, w₁ (some (.inr (i, k))) = fee C ε b i k.val)
    (σ : A →+* ℂ) (z : Option (Var X ι) → ℂ) (hz : ∀ i, ‖z i‖ = exp (r i))
    (i : I) (k : Fin (Nat.card X)) :
    ‖MvPolynomial.eval₂Hom σ z (marker i k)‖ ≤ exp (-b * pen (exp (-2*C)) b k.val) := by
  unfold marker mark
  split
  · rename_i h
    simp [h]
  · rw [MvPolynomial.eval₂Hom_X', hz]
    apply le_of_eq
    congr 1
    have h := congrFun hr (some (.inr (i,k)))
    change t * r (some (.inr (i,k))) = w₁ (some (.inr (i,k))) - fee C ε b i k.val +
      q * (0 - fee C ε b i k.val) at h
    rw [hw, sub_self, zero_add, zero_sub, fee, mul_neg, ← mul_assoc, he] at h
    exact mul_left_cancel₀ ht.ne' (h.trans (by ring))

namespace Model
variable (M : Model R)

set_option maxHeartbeats 1000000 in
theorem place [Algebra.IsAlgebraic ℚ A] (v : InfinitePlace K)
    {t q C ε : ℝ} {b : ℕ} (ht : 0 < t) (he : q*ε = t*b) (hε : 0 ≤ ε) (hb : 0 < b)
    (w : ∀ i, ι i → ℝ)
    (w₁ r : Option (Var X ι) → ℝ)
    (hr : t • r = w₁ - fill (extend X w (fee C ε b)) +
      q • fill (extend X w 0 - extend X w (fee C ε b)))
    (hw : ∀ i k, w₁ (some (.inr (i, k))) = fee C ε b i k.val)
    (H : Plane) (hs : ∀ i, R.trial.site i = H)
    (f : I → X → S.B) (hf : ∀ i x, S.cold.av (f i x) ≤ 1)
    (hint : M.IntegralAt S w₁ f)
    (B Z : ℝ)
    (ha : ∀ σ : A →+* ℂ, σ.comp j = v.embedding →
      ∀ z : Option (Var X ι) → ℂ, (∀ i, ‖z i‖ = exp (r i)) →
        ∃ (h : M.Regular (MvPolynomial.eval₂Hom σ z) C) (L : ℝ),
          ‖MvPolynomial.eval₂Hom σ z M.φ‖ ≤ exp L ∧ 0 ≤ L + Z ∧
          (𝔼 x, M.energy (MvPolynomial.eval₂Hom σ z) C h x) + L ≤ B) :
    ∃ g : MatrixShift S R.trial (extend X w (fee C ε b)) t q v,
      g.D = M.coupled b ∧ g.C = (∑ i, Leg.power S.cold.lab (f i)).atSite H ∧
      g.w₁ = w₁ ∧ g.w₂ = extend X w 0 ∧ g.M v.embedding = b * B + overhead I X := by
  have hn (i) (k : Fin (Nat.card X)) : 0 ≤ w₁ (some (.inr (i,k))) := by
    rw [hw]
    simpa [fee] using fee_mono (C := C) hε hb i (Nat.zero_le k.val)
  refine matrix_at_place v (M.coupled b) w₁ r (extend X w 0) _ (b*Z) _
    (M.cold S b w₁ hn H hs f hf hint) hr ?_
  intro σ hσ z hz
  obtain ⟨h,L,hl,hz',he'⟩ := ha σ hσ z hz
  exact M.arch _ C h b hb (marker_norm ht he w w₁ r hr hw σ z hz) hl hz' he'

end Model
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Model.place

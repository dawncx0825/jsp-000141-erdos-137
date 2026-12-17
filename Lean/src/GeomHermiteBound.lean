import GeomHermitePlace

/- Finite comparison at a common site, with an explicit Hermite error.
   The supplied data concern the perturbed sensor, the normalized
   quadratic averages and the scalar multiplier only. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Finset Newton NumberField Real
open scoped BigOperators

variable {A X I K : Type} [Field A] [CharZero A] [Field K] [NumberField K]
  [Fintype I] [Fintype X] [Nonempty X] {ι : I → Type} [∀ i, Fintype (ι i)]
  {j : K →+* A}

structure PlaceData (S : Gauss.System j) (R : Wired A X ι) (w : ∀ i, ι i → ℝ)
    (C ε t q : ℝ) (b : ℕ) (v : InfinitePlace K) where
  model : Model R
  w₁ : Option (Var X ι) → ℝ
  radius : Option (Var X ι) → ℝ
  shift : t • radius = w₁ - fill (extend X w (fee C ε b)) +
    q • fill (extend X w 0 - extend X w (fee C ε b))
  unchanged : ∀ i k, w₁ (some (.inr (i, k))) = fee C ε b i k.val
  f : I → X → S.B
  bounded : ∀ i x, S.cold.av (f i x) ≤ 1
  integral : model.IntegralAt S w₁ f
  B : ℝ
  Z : ℝ
  average : ∀ σ : A →+* ℂ, σ.comp j = v.embedding →
    ∀ z : Option (Var X ι) → ℂ, (∀ i, ‖z i‖ = exp (radius i)) →
      ∃ (h : model.Regular (MvPolynomial.eval₂Hom σ z) C) (L : ℝ),
        ‖MvPolynomial.eval₂Hom σ z model.φ‖ ≤ exp L ∧ 0 ≤ L + Z ∧
        (𝔼 x, model.energy (MvPolynomial.eval₂Hom σ z) C h x) + L ≤ B

variable {S : Gauss.System j} {R : Wired A X ι} {w : ∀ i, ι i → ℝ} {C ε t q : ℝ} {b : ℕ}

def PlaceData.price {v : InfinitePlace K} (d : PlaceData S R w C ε t q b v) (H : Plane) :=
  (Coupled.cover S.cold R.trial ((∑ i, Leg.power S.cold.lab (d.f i)).atSite H)).cost R.trial.env

set_option maxHeartbeats 1000000 in
theorem comparison [Algebra.IsAlgebraic ℚ A] [IsTotallyComplex K]
    (hsys : Core S) (W : Finset (FinPlace K))
    (ht : 0 < t) (he : q*ε = t*b) (hε : 0 ≤ ε) (hq : 0 ≤ q) (hb : 0 < b)
    (H : Plane) (hs : ∀ i, R.trial.site i = H)
    (d : ∀ v : InfinitePlace K, PlaceData S R w C ε t q b v) :
    R.debit S W t w 0 ≤
      (𝔼 σ : K →+* ℂ, let v := InfinitePlace.mk σ
        t * (b * (d v).B + overhead I X + R.trial.dim) + ((d v).price H - R.cold S w)) +
      (mass W + 1 + q) * R.drop S w (fee C ε b) := by
  choose g hg using fun v =>
    (d v).model.place v ht he hε hb w (d v).w₁ (d v).radius (d v).shift (d v).unchanged
      H hs (d v).f (d v).bounded (d v).integral (d v).B (d v).Z (d v).average
  have h := matrix_wired hsys R W ht hq w (fee C ε b) (fun _ => by simp [fee])
    (fee_mono hε hb) g (fun v => (hg v).2.2.2.1) (fun v => (d v).price H)
    (fun v => by rw [(hg v).2.1]; exact le_rfl)
  exact h.trans_eq (congrArg (· + _) (expect_congr rfl (fun σ _ => by
    dsimp only
    rw [(hg (InfinitePlace.mk σ)).2.2.2.2])))

end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.comparison

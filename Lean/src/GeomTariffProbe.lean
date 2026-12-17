import GeomHermiteBound
import GeomTariffSupply

/- Finite common experiment for S (A-P). The payload uses the actual
   routed trial, with a common number of copies and one parameter b.
   All four charges below are fixed by that trial and its site data. -/
noncomputable section
namespace Erdos137.Relative.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real Hermite Newton
open scoped BigOperators Classical

structure Probe (E : Type) [Field E] [NumberField E] (κ : ℝ) where
  A : Type
  [field : Field A]
  [char : CharZero A]
  [alg : Algebra.IsAlgebraic ℚ A]
  emb : E →+* A
  S : Gauss.System emb
  core : Core S
  X : Type
  [fx : Fintype X]
  [nx : Nonempty X]
  I : Type
  [fi : Fintype I]
  ι : I → Type
  [fj : ∀ i, Fintype (ι i)]
  R : Wired A X ι
  H : Plane
  site : ∀ i, R.trial.site i = H
  copies : ℕ
  many : 0 < copies
  b : ℕ
  pos : 0 < b
  C : ℝ
  ε : ℝ
  eps : 0 < ε
  w : ∀ i, ι i → ℝ
  d : ∀ v : InfinitePlace E, PlaceData S R w C ε (κ / b) (κ / ε) b v
  sector : I → Sector
  freq : ∀ i, ι i → ℝ
  positive : ∀ i j, 0 < freq i j

namespace Probe
attribute [local instance] field char alg fx nx fi fj
variable {E : Type} [Field E] [NumberField E] {κ : ℝ} (D : Probe E κ)

def debit (V : Finset (FinPlace E)) := D.R.debit D.S V (κ / D.b) D.w 0

def shifted := 𝔼 σ : E →+* ℂ, ((D.d (InfinitePlace.mk σ)).price D.H - D.R.cold D.S D.w)

def norms := 𝔼 σ : E →+* ℂ,
  (κ / D.b) * (D.b * (D.d (InfinitePlace.mk σ)).B + overhead D.I D.X + D.R.trial.dim)

def penalty (V : Finset (FinPlace E)) :=
  (mass V + 1 + κ / D.ε) * D.R.drop D.S D.w (fee D.C D.ε D.b)

/-- The local price corrections are the prescribed log radii, times
    the reciprocal edge frequencies and sector masses. -/
def correction := 𝔼 σ : E →+* ℂ,
  ∑ i, ∑ j, -(κ * ((D.sector i).mass / D.freq i j)) *
    (D.d (InfinitePlace.mk σ)).radius (some (.inl ⟨i,j⟩))

theorem bound [IsTotallyComplex E] (hk : 0 < κ) (V : Finset (FinPlace E)) :
    D.debit V ≤ D.norms + D.shifted + D.penalty V := by
  have hb : 0 < (D.b:ℝ) := by exact_mod_cast D.pos
  have h := comparison D.core V (div_pos hk hb)
    (show κ / D.ε * D.ε = κ / D.b * D.b by
      rw [div_mul_cancel₀ _ D.eps.ne',div_mul_cancel₀ _ hb.ne'])
    D.eps.le (div_pos hk D.eps).le D.pos D.H D.site D.d
  simpa only [debit,norms,shifted,penalty,expect_add_distrib] using h

end Probe
end Erdos137.Relative.Joint
#print axioms Erdos137.Relative.Joint.Probe.bound

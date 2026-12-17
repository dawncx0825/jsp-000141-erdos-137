import GeomEdgeTrial

/- Compare the routed trial under the same diagonal marker penalties.
   This uses the full coupled comparison, without assuming that the
   prefix products are the distinguished independent Gauss variables. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Finset NumberField Newton
open scoped BigOperators
variable {A K X : Type} [Field A] [Field K] [NumberField K] [Fintype X]
  {i : K →+* A} {S : Gauss.System i} [Nonempty X] [IsTotallyComplex K]
  [CharZero A] [Algebra.IsAlgebraic ℚ A]
variable {I : Type} [Fintype I] {ι : I → Type} [∀ j, Fintype (ι j)]

set_option maxHeartbeats 1000000 in
theorem matrix_wired (hS : Core S) (R : Wired A X ι) (W : Finset (FinPlace K))
    {t q : ℝ} (ht : 0 < t) (hq : 0 ≤ q)
    (w : ∀ j, ι j → ℝ) (f : I → ℕ → ℝ)
    (hf : ∀ j, f j 0 = 0) (hm : ∀ j, Monotone (f j))
    (g : ∀ v : InfinitePlace K, MatrixShift S R.trial (extend X w f) t q v)
    (h₂ : ∀ v, (g v).w₂ = extend X w 0)
    (B : InfinitePlace K → ℝ)
    (h₁ : ∀ v, (Coupled.cover S.cold R.trial (g v).C).cost R.trial.env ≤ B v) :
    R.debit S W t w 0 ≤
      (𝔼 σ : K →+* ℂ, let v := InfinitePlace.mk σ
        t*((g v).M v.embedding + R.trial.dim) + (B v-R.cold S w)) +
      (mass W + 1 + q)*R.drop S w f := by
  have : Costs := Cone.costs
  let N (v : FinPlace K) := S.mean v t (fun ω =>
    R.trial.price S.arena (S.lab ω) (extend X w 0))
  have hi : S.coldPrice R.trial (extend X w f) = R.cold S w - R.drop S w f := by
    rw [Wired.drop,sub_sub_cancel]
  have hh (v) (_ : v ∈ W) :
      S.mean v t (fun ω => R.trial.price S.arena (S.lab ω) (extend X w f)) ≤ N v := by
    refine Mean.mono _ (hS.bounded_price R.trial v t _)
      (hS.bounded_price R.trial v t _) fun ω => ?_
    exact R.price_le (S.generic_lab ω) w hf hm
  have h := matrix_cascade hS W ht hq g (R.cold S w) (R.drop S w f) N B hi hh h₁
    (fun v => by rw [h₂]; exact le_rfl)
  unfold Wired.debit Gauss.System.loss
  simp only [Mean.sub,Mean.const]
  exact h


end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.matrix_wired

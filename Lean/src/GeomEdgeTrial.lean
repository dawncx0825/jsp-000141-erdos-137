import GeomMatrixRig

/- Adapted from OpenAI math d8a83e95 (Apache 2.0),
   OAI/NumberTheory/Beal/PowerPrice/{Trial,Empirical}.lean.
   An input at depth j must carry V₀⋯Vⱼ, not an independent variable.
   Retain all edge variables in the ambient ring, so all perturbations
   remain polynomial, including the off-diagonal entries. -/
noncomputable section
namespace Erdos137.Relative.Hermite
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith Gauss Cone Finset

structure Wired (A X : Type) [Field A] {I : Type} (ι : I → Type) extends Rig A X ι where
  path : ∀ i, ι i → Finset (ι i)

namespace Wired
variable {A X I B K : Type} [Field A] [Field B] [Field K] [NumberField K]
    {ι : I → Type} [Fintype I] [∀ i, Fintype (ι i)] (R : Wired A X ι)

def route {D : Type} [CommMonoid D] (z : ∀ i, ι i → D) (i : I) (j : ι i) :=
  ∏ k ∈ R.path i j, z i k

def poly : I → X → MvPolynomial (Var X ι) A :=
  R.signal MvPolynomial.C (R.route (sig MvPolynomial.X))

variable [Finite X] [Nonempty X]

def trial : Trial A (Var X ι) X where
  env := R.env
  tap := R.tap
  S := I
  idx _ := Fin (Nat.card X)
  site i := up (R.top i)
  coeff i k x := mark MvPolynomial.X i k * R.poly i x ^ k.val
  sep := R.separates
  unit _ := ⟨⟨0, Nat.card_pos⟩, fun x => by simp [mark]⟩
  integral i k x := by
    apply mul_mem
    · unfold mark
      split
      · exact one_mem _
      · exact intPoly_X _
    · apply pow_mem
      exact sum_mem fun j _ =>
        mul_mem (prod_mem fun _ _ => intPoly_X _) (intPoly_C (R.integral i j x))

lemma trial_dim : R.trial.dim = (1 + Fintype.card I) * Real.log (Nat.card X) := by
  change Real.log _ + (∑ _i : I, Real.log (Nat.card (Fin (Nat.card X)))) = _
  simp [add_mul]

lemma eval (a : Arena A B) (w : ∀ i, ι i → ℝ) (f : I → ℕ → ℝ)
    (i : I) (k : Fin (Nat.card X)) (x : X) :
    a.eval (extend X w f) (R.trial.coeff i k x) =
      mark (a.x (extend X w f)) i k * R.signal a.emb (R.route (vars X a w)) i x ^ k.val := by
  dsimp only [trial]
  rw [map_mul, map_pow]
  congr 1
  · unfold mark
    split <;> simp
  simp only [poly,Rig.signal,route,sig,map_sum,map_mul,map_prod,Arena.eval_C,Arena.eval_X]
  rfl

variable {a : Arena A B} {p : PriceAt B} (ha : a.Generic p) (w : ∀ i, ι i → ℝ)

def bid (a : Arena A B) (p : PriceAt B) (w : ∀ i, ι i → ℝ) : ℝ :=
  R.trial.price a p (extend X w 0)

include ha in
lemma leg_eq {f : I → ℕ → ℝ} (i : I) (hf : f i 0 = 0) :
    R.trial.leg a p (extend X w f) i = R.leg p a.emb (R.route (vars X a w)) i (f i) := by
  apply (R.trial.gen_leg ..).unique
  erw [show (fun k x => a.eval _ _) =
       (fun k : Fin (Nat.card X) => mark (a.x (extend X w f)) i k •
          R.signal a.emb (R.route (vars X a w)) i ^ k.val)
      from funext fun k => funext fun x => R.eval a w f i k x]
  exact (Leg.gen_series_card _ _ hf).rescale fun k =>
    (Rig.av_mark ha w f i hf k).trans (p.lab.av_scl _).symm

include ha in
lemma price_eq {f : I → ℕ → ℝ} (hf : ∀ i, f i 0 = 0) :
    R.trial.price a p (extend X w f) = R.charge p a.emb (R.route (vars X a w)) f := by
  unfold Trial.price Rig.charge
  change Body.cost _ R.env = Body.cost _ R.env
  congr 1
  unfold Trial.body Rig.body
  change Body.view p.lab R.tap + (∑ i : I, _) = _
  congr 1
  exact sum_congr rfl fun i _ => congrArg (Leg.atSite · _) (R.leg_eq ha w i (hf i))

include ha in
lemma price_le [Costs] {f : I → ℕ → ℝ} (hf : ∀ i, f i 0 = 0)
    (hm : ∀ i, Monotone (f i)) :
    R.trial.price a p (extend X w f) ≤ R.bid a p w := by
  rw [bid, R.price_eq ha w (f := 0) (fun _ => rfl), R.price_eq ha w hf]
  refine Costs.cost_mono R.env (R.sep_body ..) (R.sep_body ..)
    (add_le_add le_rfl (sum_le_sum fun i _ => Leg.atSite_mono ?_ _))
  apply (Leg.gen_series_card p.lab _ (hf i)).le
  intro k
  exact p.lab.shrink_scl ((hf i).ge.trans (hm i (Nat.zero_le _)))
    ((Leg.gen_series_card _ _ (pen := 0) rfl).mem k)

variable {e : K →+* A}
def cold (P : Gauss.System e) (w : ∀ i, ι i → ℝ) :=
  R.bid P.arena P.cold w

def drop (P : Gauss.System e) (w : ∀ i, ι i → ℝ) (f : I → ℕ → ℝ) :=
  R.cold P w - P.coldPrice R.trial (extend X w f)

def debit (P : Gauss.System e) (V : Finset (FinPlace K)) (t : ℝ)
    (w : ∀ i, ι i → ℝ) (f : I → ℕ → ℝ) :=
  ∑ v ∈ V, v.place.weight * P.mean v t (P.loss R.trial (extend X w f))

end Wired
end Erdos137.Relative.Hermite
#print axioms Erdos137.Relative.Hermite.Wired.price_eq
#print axioms Erdos137.Relative.Hermite.Wired.price_le

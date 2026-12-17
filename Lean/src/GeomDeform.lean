import GeomTwoState
import OAI.NumberTheory.Beal.Gauss.Dominance
import OAI.NumberTheory.Beal.Gauss.BatchArch

/- Adapted from OpenAI math d8a83e95, Apache 2.0,
OAI/NumberTheory/Beal/Gauss/{Trial,TensorTrials,Dominance}.lean.
A deformation has the identical format and a unit in each leg,
but only its specialization is required to be integral. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real Filter Topology
open scoped Classical BigOperators
noncomputable section

variable {ν A B X : Type} [Field A] [Field B] {T : Trial A ν X}

structure Warp (T : Trial A ν X) where
  coeff : ∀ s, T.idx s → X → MvPolynomial (Option ν) A
  unit : ∀ s, ∃ k, ∀ x, coeff s k x = 1
  spec : ∀ s k x, specialize (coeff s k x) = T.coeff s k x

namespace Warp
variable (D : Warp T)

abbrev gears : Fam (MvPolynomial (Option ν) A) X :=
  Fam.tpi (fun s => .atom (T.site s) (D.coeff s))

theorem gears_unit : ∃ k, ∀ x, D.gears.coeff x k = 1 := by
  choose k hk using D.unit
  exact ⟨k,fun x => prod_eq_one (fun s _ => hk s x)⟩

variable [Finite X] (R : Rows X) (r : ℝ) {n : ℕ}

def tape : Fam (MvPolynomial (Option ν) A) X :=
  (Fam.view _ (T.listen R r)).tmul D.gears

def batch (s : Finset (Fin n → X)) := (D.tape R r).batch s

theorem batch_spec (s : Finset (Fin n → X)) (x : (T.batchTape R r s).idx) :
    specialize ((D.batch R r s).total x) = (T.batchTape R r s).total x := by
  erw [Fam.total_apply,Fam.total_apply,map_sum]
  refine sum_congr rfl fun m _ => ?_
  change specialize (∏ j, (D.tape R r).coeff (m.val j) (x j)) =
    ∏ j, (T.tape R r).coeff (m.val j) (x j)
  erw [map_prod]
  refine prod_congr rfl fun j _ => ?_
  simp only [tape,Trial.tape,Fam.tmul,Fam.view,Fam.basis,map_mul,apply_ite specialize,
    map_zero,map_one,gears,Trial.gears,Fam.tpi,Fam.atom,map_prod,spec]

variable [Finite ν] (a : Arena A B) (p : PriceAt B) (w : Option ν → ℝ)
def leg (s : T.S) : Leg p.lab X :=
  Leg.span _ (fun k x => a.eval w (D.coeff s k x)) (by
    obtain ⟨k,hk⟩ := D.unit s
    apply Submodule.subset_span
    exact ⟨k, funext fun x => by dsimp only; rw [hk,map_one]; rfl⟩)

def body : Body p.lab X :=
  Body.view p.lab T.tap + ∑ s, (D.leg a p w s).atSite (T.site s)

omit [Finite X] in
theorem leg_gen (s : T.S) :
    (D.leg a p w s).Gen (fun k x => a.eval w (D.coeff s k x)) := rfl

theorem body_sep : (D.body a p w).Sep :=
  (Body.sep_view (V:=T.tap) (fun _ _ => T.sep _ _)).add_right _

omit [Finite X] in
theorem gears_gen :
    (∑ s, (D.leg a p w s).atSite (T.site s)).Gen (D.gears.mapCoeff (a.eval w)) := by
  refine (Body.gen_sum fun s => (D.leg_gen a p w s).atSite (T.site s)).reindex
    (Equiv.refl _) (fun _ _ _ => Iff.rfl) ?_
  intro x j
  exact (map_prod (a.eval w) _ _).symm

theorem tape_gen : ((D.body a p w).backed R r).Gen
    ((Fam.view _ (T.listen R r)).tmul (D.gears.mapCoeff (a.eval w))) := by
  rw [Body.backed,body,add_right_comm,← Body.view_sup]
  exact (Body.view_gen _ _).add (D.gears_gen ..)

def price := (D.body a p w).cost T.env
def stage := ((D.body a p w).backed R r).ord - r * R.base

variable [Costs]
theorem batch_ord (s : Finset (Fin n → X)) :
    (((D.body a p w).backed R r).batch s).ord =
      poly a p (T.batchTape R r s).lay (D.batch R r s).total w := by
  rw [Costs.ord_eq ((D.tape_gen ..).batch s)]
  exact congrArg (p.price.real (T.batchTape R r s).lay)
    (funext fun _ => Fam.total_batch_map D.gears (a.eval w) s _)

theorem tendsto_stage [Nonempty X] (hR : T.env = R.env) :
    Tendsto (fun r => D.stage R r a p w) atTop (𝓝 (D.price a p w)) := by
  rw [price,hR]
  exact Costs.tendsto_cost R (D.body_sep ..)

end Warp
end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.Warp.batch_spec
#print axioms Erdos137.Relative.Newton.Warp.batch_ord

import GeomTwoState
import OAI.NumberTheory.Beal.Gauss.Dominance
import OAI.NumberTheory.Beal.Gauss.BatchArch
import OAI.NumberTheory.Beal.Cone.Ordinary

/-! S §A4 has a single matrix acting on the full multi-index. Its
common multiplier can change even the all-zero entry. The only
specialization required below is equality of the arrays at D=1.
No factorization or unit of the deformed array is assumed. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real Filter Topology
open scoped Classical BigOperators
noncomputable section

variable {ν A B X : Type} [Field A] [Field B] {T : Trial A ν X}

structure Coupled (T : Trial A ν X) where
  array : X → T.gears.idx → MvPolynomial (Option ν) A
  spec : ∀ x k, specialize (array x k) = T.gears.coeff x k

namespace Coupled
variable (D : Coupled T)

abbrev gears : Fam (MvPolynomial (Option ν) A) X :=
  ⟨T.gears.idx,T.gears.lay,D.array⟩

variable [Finite X] (R : Rows X) (r : ℝ) {n : ℕ}

abbrev tape := (Fam.view _ (T.listen R r)).tmul D.gears
abbrev batch (s : Finset (Fin n → X)) := (D.tape R r).batch s

theorem batch_spec (s : Finset (Fin n → X)) (x : (T.batchTape R r s).idx) :
    specialize ((D.batch R r s).total x) = (T.batchTape R r s).total x := by
  erw [Fam.total_apply,Fam.total_apply,map_sum]
  refine sum_congr rfl fun m _ => ?_
  change specialize (∏ j, (D.tape R r).coeff (m.val j) (x j)) =
    ∏ j, (T.tape R r).coeff (m.val j) (x j)
  erw [map_prod]
  refine prod_congr rfl fun j _ => ?_
  simp only [Trial.tape,Fam.tmul,Fam.view,Fam.basis,map_mul,apply_ite specialize,
    map_zero,map_one,gears,spec]

variable [Finite ν] (a : Arena A B) (p : PriceAt B) (w : Option ν → ℝ)

def cover (T : Trial A ν X) (C : Body p.lab X) := Body.view p.lab T.tap + C

omit [Finite ν] in
theorem cover_sep (C : Body p.lab X) : (cover (T:=T) p C).Sep :=
  (Body.sep_view (V:=T.tap) (fun _ _ => T.sep _ _)).add_right _

set_option maxHeartbeats 700000 in
theorem batch_le (hp : Good a p) (C : Body p.lab X)
    (sim : C.out.Sim p.lab.int (D.gears.mapCoeff (a.eval w)))
    {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    poly a p (T.batchTape R r s).lay (D.batch R r s).total w ≤
      (((cover (T:=T) p C).backed R r).batch s).ord := by
  have hgen : ((cover (T:=T) p C).backed R r).Gen
      ((Fam.view _ (T.listen R r)).tmul C.out) := by
    rw [cover,Body.backed,add_right_comm,← Body.view_sup]
    exact (Body.view_gen _ _).add C.out_gen
  let V := Fam.view p.lab.K (T.listen R r)
  have hsim := (Fam.sim_refl V).tmul sim
  have hbatch : ((V.tmul C.out).batch s).Sim p.lab.int
      ((V.tmul (D.gears.mapCoeff (a.eval w))).batch s) :=
    Fam.Sim.tpi fun j => hsim.comap (fun x : s => x.val j)
  have hn : (D.batch R r s).total ≠ 0 := by
    intro he
    exact T.batchTape_ne R r hs (funext fun x =>
      (D.batch_spec R r s x).symm.trans (by erw [he]; exact map_zero _))
  have hn' := eval_ne (hp.inj w) hn
  have h := Cone.Proof.val_le_of_sim (L:=p.lab) hbatch
  have he : ((V.tmul (D.gears.mapCoeff (a.eval w))).batch s).total =
      a.eval w ∘ (D.batch R r s).total :=
    funext fun _ => Fam.total_batch_map D.gears (a.eval w) s _
  rw [he,p.lab.price.val_eq_real _ hn'] at h
  rw [Cone.Proof.ord_eq (hgen.batch s)]
  exact WithBot.coe_le_coe.mp (h.trans (p.lab.price.val_le_real ..))

end Coupled
end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.Coupled.batch_le

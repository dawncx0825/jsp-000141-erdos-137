import ScalarBank
import ScalarTriangle
namespace Erdos137.Scalar.Frame
open Module NumberField Matrix Finset Sink Setting Filter Topology
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E]
  {N d m : ℕ} {S C X : Type}
  {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}

set_option maxHeartbeats 500000
structure Stage (A : Chain E (Space E N) (S × ℕ)) (T D : ℕ → Request S C X)
    (B : Meter E (2*N)) (hb : ∀ v, (B v).det ≠ 0) (m d : ℕ) where
  us : List (A.U →ₗ[E] Space E N)
  fs : List (A.U →ₗ[E] Space E N)
  gs : List (A.U →ₗ[E] Space E N)
  ts : List (Row E S N)
  xs : List (Row E S N)
  ys : List (Row E S N)
  built : A.Built us fs gs ts xs ys
  ht : ts.length*(2*N+1) = m
  hd : (xs++ys).length*(2*N+1) ≤ m
  first : Rack (N:=N) ts T B hb
  rest : Rack (N:=N) (xs++ys) D B hb
  bound : ∀ (e : Energy (Space E N)) (x : A.U), Chain.work e (fs ++ A.read :: gs) x ≤ 4^d*Chain.work e us x

namespace Stage
variable {A : Chain E (Space E N) (S × ℕ)} {T D : ℕ → Request S C X}
  (P : Stage (N:=N) A T D B hb m d)

theorem len : (P.fs ++ P.gs).length = (P.xs ++ P.ys).length := by
  rw [List.length_append,List.length_append,P.built.device.1.length,P.built.device.2.length]

def initial (l : ℕ) : (Fin m → E) ≃ₗ[E] A.U :=
  ((reshape (E:=E) (d:=P.ts.length) (n:=2*N+1) P.ht).trans (rackMap P.first l)).trans P.built.inputs.table.symm

def residual (l : ℕ) : A.U →ₗ[E] (Fin m → E) :=
  (pad P.hd).comp (((reshape (E:=E) (d:=(P.xs++P.ys).length) (n:=2*N+1) rfl).symm.toLinearMap).comp
    ((rackMap P.rest l).symm.toLinearMap.comp (bank _ P.len)))

def act (l : ℕ) : (Fin m → E) →ₗ[E] (Space E N × (Fin m → E)) :=
  (A.read.prod (P.residual l)).comp (P.initial l).toLinearMap

theorem initial_bound : ∀ᶠ l in atTop, ∀ v x,
    Chain.work (meterEnergy (N:=N) B hb v) P.us (P.initial l x) ≤ 4*fieldSq v x := by
  filter_upwards [rack_bounds P.first] with l hl
  intro v x
  rw [← P.built.inputs.sum_table,show P.built.inputs.table (P.initial l x) =
      rackMap P.first l (reshape P.ht x) from P.built.inputs.table.apply_symm_apply _]
  simp_rw [meter_eq]
  rw [← reshape_sum P.ht x]
  exact (hl v _).1

theorem residual_bound : ∀ᶠ l in atTop, ∀ v y,
    fieldSq v (P.residual l y) ≤ 4*Chain.work (meterEnergy (N:=N) B hb v) (P.fs ++ P.gs) y := by
  filter_upwards [rack_bounds P.rest] with l hl
  intro v y
  simp only [residual,LinearMap.comp_apply,LinearEquiv.coe_coe,pad_sum,flatten_sum]
  rw [← bank_sum _ P.len]
  simp_rw [meter_eq]
  exact (hl v _).2

theorem act_bound : ∀ᶠ l in atTop, ∀ v x,
    cost v (B v) (P.act l x).1 + fieldSq v (P.act l x).2 ≤
      4^(d+2)*fieldSq v x := by
  filter_upwards [P.initial_bound,P.residual_bound] with l hi hr
  intro v x
  let e := meterEnergy (N:=N) B hb v
  let y := P.initial l x
  have hw := (P.bound e y).trans (mul_le_mul_of_nonneg_left (hi v x) (by positivity))
  have hh := hr v y
  rw [Chain.work_append,Chain.work_cons] at hw
  rw [Chain.work_append] at hh
  change cost v (B v) (A.read y) + fieldSq v (P.residual l y) ≤ _
  rw [← meter_eq (N:=N) B hb, pow_add]
  change e.e (A.read y) + _ ≤ _
  change fieldSq v (P.residual l y) ≤ 4*(Chain.work e P.fs y + Chain.work e P.gs y) at hh
  linarith only [hw,hh,e.nonneg (A.read y)]

end Stage
end
end Erdos137.Scalar.Frame
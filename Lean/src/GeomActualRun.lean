import GeomActualSite

/- Install the forms of every infinite place at one common trial
   size. All tests below that threshold are padded, so the uniform
   realization need only construct polynomials at larger sizes. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter
open scoped Classical BigOperators Topology
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} {κ C M δ ε T u : ℝ} {b : ℕ}
  (hk : 0 < κ) [Fintype X] [Nonempty X] (U : Joint.Common E)

def stage (hu : 0 < u) (hb : 0 < b)
    (hg : ∀ v, Good G P g hk C v n M δ)
    (F : ∀ v, Form G P g hk C v n b T u M δ) :
    (routing G P g n).Stage κ T C u b
      ((Calibrated.ledger G P hk g n).radii (G.mux P) g C) where
  out v := (F v).O
  w v := (routing G P g n).weights (adjust G P g C (rad G P g hk C v n)) κ T C u b
  m _ := M/b
  info v := (F v).site hu hb (hg v)
  paths v i t := adjust_path G P g C (rad G P g hk C v n) i t

structure Series (C : ℝ) (n : ℕ) (M T u δ : ℝ) where
  good : ∀ v, Good G P g hk C v n M δ
  small : 0 < u
  n₀ : ℕ
  positive : 0 < n₀
  form : ∀ b, n₀ ≤ b → ∀ v, Form G P g hk C v n b T u M δ

namespace Series
variable {G P g hk}
  (S : Series G P g hk C n M T u δ)

def batch : (routing G P g n).Batch κ T C u
    ((Calibrated.ledger G P hk g n).radii (G.mux P) g C) where
  n := S.n₀
  positive := S.positive
  d b h := stage G P g hk S.small (S.positive.trans_le h) S.good (S.form b h)

omit [Nonempty X] in
theorem shifted : Shifted G P g S.batch := by
  intro v s
  filter_upwards [eventually_ge_atTop S.batch.n] with b hb
  refine ⟨0,fun x => ?_⟩
  rw [Routing.Batch.inputs,dite_eq_left hb,add_zero]
  exact (S.form b hb v).first x s

omit [Nonempty X] in
theorem norms (h : 2*κ*δ ≤ ε/4) :
    (Calibrated.ledger G P hk g n).Norms (G.mux P) U (tail G P) S.batch ε := by
  refine (U.Z.tendsto_b.eventually (eventually_ge_atTop S.batch.n)).frequently.mono ?_
  intro k hk'
  refine ⟨hk',?_⟩
  intro v
  change κ * ((Calibrated.ledger G P hk g n).norm (G.mux P) g (tail G P) v + 2*δ) ≤ _
  linarith only [h]

omit [Nonempty X] in
theorem fixed (v : InfinitePlace E) (b : ℕ) (h : S.n₀ ≤ b) :
    (S.batch.inputs b v).w = view G P g κ T C u M b (rad G P g hk C v n) := by
  rw [Routing.Batch.inputs,dite_eq_left (show S.batch.n ≤ b from h)]
  rfl

end Series
end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.stage
#print axioms Erdos137.Relative.Multiplex.Gather.Series.norms
#print axioms Erdos137.Relative.Multiplex.Gather.Series.fixed

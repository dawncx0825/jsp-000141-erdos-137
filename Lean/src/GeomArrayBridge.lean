import GeomArmForm
import GeomActualPrice

/- One common sequence of marked quotient polynomials and covariance
   entries. The initial variable of each marked path is its prelude.
   Its absolute value and its contribution to the actual leg follow
   from the chosen trial without a separate reading hypothesis. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Real NumberField Filter
open scoped Classical BigOperators Topology

variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} {κ C M δ T u ε : ℝ} (hk : 0 < κ) (U : Joint.Common E)
  [Fintype X] [Nonempty X]

structure ArrayData (C : ℝ) (n : ℕ) (M T u δ : ℝ) where
  positive : 0 < M
  small : 0 < u
  good : ∀ v, Good G P g hk C v n M δ
  ready : ∀ v, Prepared G P g hk C v n T u M
  n₀ : ℕ
  size : 0 < n₀
  arm : ∀ b, n₀ ≤ b → ∀ v p, ¬ ordinaryPath G p →
    (routing G P g n).Arm T b (load G P g hk C v n T u b) (M/b) p
  anchor : ∀ b (h : n₀ ≤ b) v m (p : Clock.Selected (pin G D m) n),
    (arm b h v p.val (nonordinary G m p)).start = cursor G P g m p 0
  link : ∀ b (h : n₀ ≤ b) v,
    (routing G P g n).Coupling (combine (ready v) (arm b h v))
  bound : ∀ b (h : n₀ ≤ b) v, Local (link b h v) δ

namespace ArrayData
variable {G P g hk}
  (F : ArrayData G P g hk C n M T u δ)

def series : Series G P g hk C n M T u δ where
  good := F.good
  small := F.small
  n₀ := F.n₀
  positive := F.size
  form b h v := (F.bound b h v).form F.positive.le

def quotient (b : ℕ) (v : InfinitePlace E) (m : Mark G)
    (p : Clock.Selected (pin G D m) n) (x : ((G.mux P).grid g n).Assign b) :
    MvPolynomial ((routing G P g n).Vars b) (AlgebraicClosure E) :=
  if h : F.n₀ ≤ b then (F.arm b h v p.val (nonordinary G m p)).z x else 0

omit [Nonempty X] in
theorem product (b : ℕ) (hb : F.n₀ ≤ b) (v : InfinitePlace E) (m : Mark G)
    (p : Clock.Selected (pin G D m) n) (x : ((G.mux P).grid g n).Assign b) :
    (F.series.batch.inputs b v).P p.val x =
      MvPolynomial.X ((routing G P g n).coord b p.val (cursor G P g m p 0)) *
        F.quotient b v m p x := by
  rw [Routing.Batch.inputs,dite_eq_left (show F.series.batch.n ≤ b from hb)]
  let Z := combine (F.ready v) (F.arm b hb v)
  change MvPolynomial.X ((routing G P g n).coord b p.val (Z p.val).start) *
    (Z p.val).z x = _
  unfold Z
  rw [marked,quotient,dite_eq_left hb,F.anchor]

def lift (v : InfinitePlace E) (m : Mark G) (p : Clock.Selected (pin G D m) n)
    (k : (U.Z.coldLab U.P.v₀).ι) (x : ((G.mux P).grid g n).Assign (U.Z.b k.1)) :=
  U.S.arena.eval (view G P g κ T C u M (U.Z.b k.1) (rad G P g hk C v n))
    (F.quotient (U.Z.b k.1) v m p x)

omit [Nonempty X] in
set_option maxHeartbeats 800000 in
theorem actual (v : InfinitePlace E)
    (ho : (Routing.schedule U ((G.mux P).grid g n) κ (rad G P g hk C v n)).OK T)
    (m : Mark G) (p : Clock.Selected (pin G D m) n) :
    ∀ᶠ k in (U.Z.coldLab U.P.v₀).U,
      (fun x => headVar G P g U m C (rad G P g hk C v n) κ T u M p k.1 * F.lift U v m p k x) =
      Routing.output U _ (F.series.batch.suitable U v) ho p.val k.1 := by
  have hl := U.Z.tendsto_b.eventually (eventually_ge_atTop F.n₀)
  filter_upwards [(U.Z.coldLab U.P.v₀).eventually_fst.mpr hl] with k hk'
  funext x
  change _ = U.S.arena.eval (F.series.batch.inputs (U.Z.b k.1) v).w
    ((F.series.batch.inputs (U.Z.b k.1) v).P p.val x)
  rw [F.product _ hk' v m p x,F.series.fixed _ _ hk',map_mul,Arena.eval_X]
  rfl

end ArrayData
end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.ArrayData.actual

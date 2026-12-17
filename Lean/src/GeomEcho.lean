import GeomDormantPaid

/- An off-diagonal covariance can change a coordinate that has
   already left the live slice. Keep these changes explicitly.
   They are affine in live inputs and local letters only. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor ProbeCalculus Profile WindowPrice WindowPrice.Mux Filter Finset Cascade Prelude
open Hermite MvPolynomial Newton
open scoped Classical
variable {K X D I F : Type} [Field K] [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype D] [DecidableEq D] {A : Env X} {n q : ℕ} {c : I ↪ D}

structure Echo (K : Type) [Field K] (c : I ↪ D) (n : ℕ) where
  send : ∀ q, Selected c n → Live c n q → Ink c n K
  add : ∀ q, Selected c n → Socket c n q × Bool → Ink c n K

namespace Echo
variable (Y : Echo K c n) (B : Device K c n) (P : Mux K A Unit D 1) (g : Factor)
    (e : K →+* F) {l : ℝ} (x : (P.grid g n).Assign l)

def changeAt (q : ℕ) (i : Selected c n) : Ink c n F :=
  (∑ t, MvPolynomial.map e (Y.add q i t) * C (B.localValue P g e x t)) +
    ∑ k, MvPolynomial.map e (Y.send q i k) *
      B.node P g e x k.val.1 (k.val.2.val+1)

def final (i : Selected c n) := B.node P g e x i 0 +
  ∑ q ∈ range (beginAt c i), Y.changeAt B P g e x q i

structure Safe : Prop where
  main : ∀ q i k, Y.send q i k ∈ intPoly _ _
  aux : ∀ q i t, Y.add q i t ∈ intPoly _ _
  reset : ∀ q i k, specialize (Y.send q i k) = 0
  resetAux : ∀ q i t, specialize (Y.add q i t) = 0

theorem final_int (h : Y.Safe) (hb : B.Safe) (i : Selected c n) :
    Y.final B P g e x i ∈ intPoly _ _ := by
  refine add_mem (B.node_int P g e x hb i 0) (sum_mem fun q _ => add_mem ?_ ?_)
  · exact sum_mem fun t _ => mul_mem (integral_map (h.aux q i t) e)
      (intPoly_C (B.local_int P g e x t))
  exact sum_mem fun k _ => mul_mem (integral_map (h.main q i k) e)
    (B.node_int P g e x hb _ _)

theorem reset (h : Y.Safe) (i : Selected c n) :
    specialize (Y.final B P g e x i) = specialize (B.node P g e x i 0) := by
  simp only [final,changeAt,map_add,map_sum,map_mul,specialize_map,h.reset,h.resetAux,
    map_zero,zero_mul,sum_const_zero,add_zero]

variable [NumberField K] {v : FinPlace K} {M : ℝ} {w : Axes c n → ℝ}
  {hw : ∀ q, Layer.Order.Weights (ν c P g) w (fun p : Live c n q => p.val) M}

structure Valid (v : FinPlace K) (w : Axes c n → ℝ) (M : ℝ) : Prop where
  send : ∀ q i, q < beginAt c i → ∀ k,
    (∀ d ∈ (Y.send q i k).support, v.abv ((Y.send q i k).coeff d) ≤ 1) ∧
    High (shiftWeight w M) (w k.val - M) (Y.send q i k)
  add : ∀ q i, q < beginAt c i → ∀ t,
    (∀ d ∈ (Y.add q i t).support, v.abv ((Y.add q i t).coeff d) ≤ 1) ∧
    ∃ k : Live c n q, High (shiftWeight w M) (w k.val - M) (Y.add q i t)

theorem final_high (hm : 0 < M) (h : Y.Valid v w M) (hb : B.Valid P g v w M hw)
    (i : Selected c n) : High (shiftWeight w M) 0 (Y.final B P g e x i) := by
  refine (B.node_high P g e x hm hb i 0).add (High.sum fun q hq => High.add ?_ ?_)
  · refine High.sum fun t _ => ?_
    obtain ⟨k,he⟩ := (h.add q i (mem_range.mp hq) t).2
    have hp : M ≤ w k.val := (Node.allow M hm.le).trans ((hw q).large k)
    exact ((he.weaken (sub_nonneg.mpr hp)).embed e).right _
  refine High.sum fun k _ => ?_
  have hp : M ≤ w k.val := (Node.allow M hm.le).trans ((hw q).large k)
  have he := ((h.send q i (mem_range.mp hq) k).2.weaken (sub_nonneg.mpr hp)).embed e
  exact (he.mul (B.node_high P g e x hm hb _ _)).weaken (by simp)

end Echo
end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.Echo.final_high
#print axioms Erdos137.Relative.Multiplex.Clock.Echo.final_int
#print axioms Erdos137.Relative.Multiplex.Clock.Echo.reset

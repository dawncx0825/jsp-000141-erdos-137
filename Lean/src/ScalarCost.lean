import ScalarBooks

/- Signed cost of a complete source and sink pair. The coefficients
in Charge may depend on M,n,K but never on the common cutoff. -/
namespace Erdos137.Scalar.Sink
open Finset
noncomputable section
variable {A T S J X : Type} {atom : A → T → ℝ} [Fintype S] [Fintype J]

namespace Request
def flag (R : Request S J X) (s : S) : ℕ :=
  if R.high s ∧ R.L (R.tag s) < R.H (R.tag s) then 1 else 0

omit [Fintype S] [Fintype J] in
theorem flag_id (R : Request S J X) (s : S) : R.Z * R.flag s = R.mark s := by
  unfold flag mark
  split <;> simp
end Request

namespace Book
variable (P : Book atom J S)

def phase (R : Phase S J X) (Z m w k : ℕ) (t : T) :=
  ∑ i ∈ range k, (P.dispersion Z m (R.packet w i) 0 t +
    P.W (R.packet w i) (R.excess w i) t)

def loss (R : Phase S J X) (w k : ℕ) := ∑ i ∈ range k, P.C (R.excess w i)

def two (R : Flow S J X) (Z m w k : ℕ) (t : T) :=
  P.phase R.toPhase Z m w k t + P.phase R.lower Z m w k t

def twoLoss (R : Flow S J X) (w k : ℕ) := P.loss R.toPhase w k + P.loss R.lower w k

theorem phase_charge (R : Phase S J X) (Z m w k : ℕ) :
    Charge atom (P.phase R Z m w k) (P.loss R w k) :=
  charge_sum (range k) (fun i t => P.dispersion Z m (R.packet w i) 0 t +
    P.W (R.packet w i) (R.excess w i) t) (fun i => P.C (R.excess w i))
    (fun i _ => P.sink Z m (R.packet w i) (R.excess w i))

theorem two_charge (R : Flow S J X) (Z m w k : ℕ) :
    Charge atom (P.two R Z m w k) (P.twoLoss R w k) :=
  (P.phase_charge R.toPhase Z m w k).add (P.phase_charge R.lower Z m w k)

/-- Two comparisons for the source, with their two terminal sink
profiles. The first packet has zero extension and the middle packet
has zero indicator. -/
def headCost (R : Request S J X) (m : ℕ) (t : T) :=
  (P.dispersion R.Z m 0 1 t + P.W 0 0 t) +
  (P.dispersion R.Z m R.H 0 t + P.W R.H 0 t) +
  (P.dispersion R.Z m R.L R.flag t + P.W R.L 0 t)

theorem head_charge (R : Request S J X) (m : ℕ) :
    Charge atom (P.headCost R m) (R.Z*(P.C 1 + P.C R.flag)) := by
  have h := ((P.source R.Z m 0 1).add (P.source R.Z m R.H 0)).add
    (P.source R.Z m R.L R.flag)
  rw [P.cz,mul_zero,add_zero,← mul_add] at h
  exact h

/-- Pay the source and absorb the (possibly different) displaced line
of a single exchange. The same dyadic parameters may serve both. -/
def bill (R D : Request S J X) (m w k : ℕ) (t : T) :=
  P.headCost R m t + P.two R.first R.Z m w k t +
    P.two R.second R.Z m w k t + P.two D.sink D.Z m w k t

def coreBill (R D : Request S J X) (w k : ℕ) :=
  R.Z*(P.C 1 + P.C R.flag) + P.twoLoss R.first w k +
    P.twoLoss R.second w k + P.twoLoss D.sink w k

theorem bill_charge (R D : Request S J X) (m w k : ℕ) :
    Charge atom (P.bill R D m w k) (P.coreBill R D w k) :=
  (((P.head_charge R m).add (P.two_charge R.first R.Z m w k)).add
    (P.two_charge R.second R.Z m w k)).add (P.two_charge D.sink D.Z m w k)

def CoreBound (c : ℝ) : Prop :=
  ∀ (w : ℕ) (f : S → ℕ), (∀ s, f s ≤ w) → P.C f ≤ c*w^2

theorem loss_le (R : Phase S J X) (w k : ℕ) {c : ℝ} (hc : P.CoreBound c) :
    P.loss R w k ≤ k*(c*w^2) := by
  unfold loss
  calc
    _ ≤ ∑ _ ∈ range k, (c*w^2) := by
      refine Finset.sum_le_sum fun i _ => hc w _ (fun s => ?_)
      exact (compare _ _ (R.high s) w i (R.le (R.tag s))).2.2.2
    _ = _ := by simp

theorem two_le (R : Flow S J X) (w k : ℕ) {c : ℝ} (hc : P.CoreBound c) :
    P.twoLoss R w k ≤ 2*k*(c*w^2) := by
  rw [two_mul,add_mul]
  exact add_le_add (P.loss_le _ _ _ hc) (P.loss_le _ _ _ hc)

theorem bill_le (R D : Request S J X) (w k : ℕ) {c : ℝ} (hc : P.CoreBound c) :
    P.coreBill R D w k ≤ 2*R.Z*c+6*k*(c*w^2) := by
  have h1 : P.C 1 ≤ c := by simpa using hc 1 1 (fun _ => le_rfl)
  have h2 : P.C R.flag ≤ c := by
    simpa using hc 1 R.flag (fun s => by unfold Request.flag; split <;> decide)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg (α := ℝ) R.Z)
  unfold coreBill
  linarith only [h3,P.two_le R.first w k hc,P.two_le R.second w k hc,P.two_le D.sink w k hc]

end Book
end
end Erdos137.Scalar.Sink

import ScalarBoards
import ScalarDot

/- Signed dot products on the actual input and residual lists of
the two circuits. All mixed entries have the negative sign. -/
namespace Erdos137.Scalar.Sink
open Finset Erdos137.Relative Erdos137.Shift.Band
noncomputable section
variable {S C U J L K : Type} [Field K] {X M N Z : ℕ}

namespace Request
variable (T D : Request S C U)

def netDot (w k : ℕ) (s z : S ⊕ U) : ℝ :=
    (dots s z (T.inputs w k):ℝ) + dots s z (D.sink.inputs w k) -
      dots s z (T.residues w k) - dots s z (D.sink.residues w k)

theorem netDot_balance (w k : ℕ) (ht : 2*T.Z ≤ k*w) (hd : 2*D.Z ≤ k*w) (s z : S ⊕ U) :
    T.netDot D w k s z =
      (dot s z T.sink.inlet:ℝ) - dot s z D.sink.inlet -
        ((T.sourceEdges w k s z + D.sink.edges w k s z:ℕ):ℝ) := by
  have h₁ := congrArg (Nat.cast (R:=ℝ)) (T.source_balance w k ht s z)
  have h₂ := congrArg (Nat.cast (R:=ℝ)) (D.sink_balance w k hd s z)
  rw [netDot]
  push_cast at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem netDot_mixed (w k : ℕ) (ht : 2*T.Z ≤ k*w) (hd : 2*D.Z ≤ k*w) (s : S) (z : U) :
    T.netDot D w k (.inl s) (.inr z) = -T.crossCharge D w k (s,z) := by
  rw [T.netDot_balance D w k ht hd]
  simp [dot,sink,Flow.inlet,T.zero,D.zero,crossCharge]

theorem netDot_ext (w k : ℕ) (ht : 2*T.Z ≤ k*w) (hd : 2*D.Z ≤ k*w) (s z : U) :
    T.netDot D w k (.inr s) (.inr z) = 0 := by
  rw [T.netDot_balance D w k ht hd,T.source_exterior,D.sink.out_zero]
  simp [dot,sink,Flow.inlet,T.zero,D.zero]

theorem netDot_core (w k : ℕ) (ht : 2*T.Z ≤ k*w) (hd : 2*D.Z ≤ k*w)
    (s z : S) (hs : T.sink.Match s z) (he : D.sink.Match s z) :
    T.netDot D w k (.inl s) (.inl z) =
      (T.orderAt s:ℝ)*T.orderAt z - (D.orderAt s:ℝ)*D.orderAt z := by
  rw [T.netDot_balance D w k ht hd,T.source_core w k s z hs,D.sink.core_zero w k s z he]
  simp only [dot,add_zero,Nat.cast_zero,sub_zero,Nat.cast_mul,orderAt]

end Request

namespace Lines
variable {R : Rule X M L} {Y : ℝ} (Q : Lines J R Y Z)

def material (n w k : ℕ) (s z : (J × Cell X) ⊕ (L × ℝ)) :=
  ∑ l ∈ range n, (Q.T l).netDot (Q.D l) w k s z

theorem material_mixed (n w k : ℕ) (hk : 2*Z ≤ k*w) (s : J × Cell X) (z : L × ℝ) :
    Q.material n w k (.inl s) (.inr z) =
      -∑ l ∈ range n, (Q.T l).crossCharge (Q.D l) w k (s,z) := by
  rw [material,← sum_neg_distrib]
  exact sum_congr rfl (fun i _ => Request.netDot_mixed _ _ _ _
    (by rw [Q.ht]; exact hk) (by rw [Q.hd]; exact hk) _ _)

theorem material_ext (n w k : ℕ) (hk : 2*Z ≤ k*w) (s z : L × ℝ) :
    Q.material n w k (.inr s) (.inr z) = 0 :=
  sum_eq_zero fun i _ => Request.netDot_ext _ _ _ _
    (by rw [Q.ht]; exact hk) (by rw [Q.hd]; exact hk) _ _

variable {Q} {P : Chart (J × Cell X) (Bool × Cell X) J (L × ℝ)}
  {b : Prop} {ts ds : List (Row K (J × Cell X) N)}

theorem Tracks.material_core (h : Q.Tracks P b ts ds) (n w k : ℕ) (hk : 2*Z ≤ k*w)
    (s z : J × Cell X) (hs : P.touch s z) :
    Q.material n w k (.inl s) (.inl z) = Q.dot n s z := by
  rw [dot,Request.scores,Request.scores,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => Request.netDot_core _ _ _ _
    (by rw [Q.ht]; exact hk) (by rw [Q.hd]; exact hk) _ _
    (h.2.2.2 i s z hs).1 (h.2.2.2 i s z hs).2)

end Lines
end
end Erdos137.Scalar.Sink

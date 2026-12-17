import ScalarStack
import ShiftSchedule
import ScalarCoreReceipt

/- A single choice of requests serves every exterior cutoff. Neither
the filtered rows nor the core contributions depend on that cutoff. -/
namespace Erdos137.Scalar.Sink
open Setting Erdos137.Relative Erdos137.Shift.Band
open scoped Classical
noncomputable section
variable {J L K S C U : Type} [Field K] {X M N Z : ℕ}

def Admitted (P : Chart S C J U) (Z : ℕ) (marked : Prop) (R : Request S C U) : Prop :=
  R.Z = Z ∧ R.D = P.D ∧ (marked → R.tag = P.cell) ∧
    ∀ s z, P.touch s z → R.sink.Match s z

def Ticket (P : Chart S C J U) (N Z : ℕ) (marked : Prop) (T : Row K S N) :=
  Supplied T (Admitted P Z marked)

theorem Supply.ticket {T : Row K S N} {P : Chart S C J U} (h : Supply P N Z T) :
    Ticket P N Z False T := by
  obtain ⟨A,ha,R,hr,hq⟩ := h
  exact ⟨R,fun i => ⟨(hr i).1,(hr i).2.1,False.elim,(hr i).2.2⟩,A,ha,hq⟩

theorem Ticket.supply {T : Row K S N} {P : Chart S C J U} {b : Prop} (h : Ticket P N Z b T) :
    Supply P N Z T := by
  obtain ⟨R,hr,A,ha,hq⟩ := h
  exact ⟨A,ha,R,fun i => ⟨(hr i).1,(hr i).2.1,(hr i).2.2.2⟩,hq⟩

namespace Lines
variable {R : Rule X M L} {Y : ℝ}
  {P : Chart (J × Cell X) (Bool × Cell X) J (L × ℝ)}
  {b : Prop} {ts ds : List (Row K (J × Cell X) N)}

def Tracks (A : Lines J R Y Z) (P : Chart (J × Cell X) (Bool × Cell X) J (L × ℝ))
    (b : Prop) (ts ds : List (Row K (J × Cell X) N)) : Prop :=
  Stacked ts A.T ∧ Stacked ds A.D ∧
  (∀ l, b → (A.T l).tag = P.cell ∧ (A.D l).tag = P.cell) ∧
  ∀ l s z, P.touch s z → (A.T l).sink.Match s z ∧ (A.D l).sink.Match s z

theorem track (h : P.D = R.extend Y)
    (ht : ∀ T ∈ ts, Ticket P N Z b T) (hd : ∀ T ∈ ds, Ticket P N Z b T) :
    ∃ A : Lines J R Y Z, A.Tracks P b ts ds := by
  have hz : Admitted P Z b (Request.emptyAt P Z) := ⟨rfl,rfl,fun _ => rfl,fun _ _ _ _ _ => rfl⟩
  obtain ⟨T,hT,hs⟩ := stack ts _ _ hz ⟨rfl,rfl⟩ ht
  obtain ⟨D,hD,he⟩ := stack ds _ _ hz ⟨rfl,rfl⟩ hd
  exact ⟨⟨T,D,fun i => (hT i).2.1.trans h,fun i => (hD i).2.1.trans h,
    fun i => (hT i).1,fun i => (hD i).1⟩,hs,he,
    fun l hb => ⟨(hT l).2.2.1 hb,(hD l).2.2.1 hb⟩,
    fun l s z hh => ⟨(hT l).2.2.2 _ _ hh,(hD l).2.2.2 _ _ hh⟩⟩

variable {A : Lines J R Y Z}

theorem Tracks.reset_at (h : A.Tracks P b ts ds) (t : ℝ) :
    (reset A t).Tracks P b ts ds := h

def dot (A : Lines J R Y Z) (n : ℕ) (s z : J × Cell X) :=
  Request.scores A.T n s z - Request.scores A.D n s z

theorem Tracks.dot_eq (h : A.Tracks P b ts ds) (n : ℕ)
    (ht : ts.length*(2*N+1) ≤ n) (hd : ds.length*(2*N+1) ≤ n) :
    A.dot n = (ts.map prodCost).sum - (ds.map prodCost).sum := by
  funext s z
  rw [dot,h.1.scores n ht,h.2.1.scores n hd]
  rfl

theorem Tracks.no_edge (h : A.Tracks P b ts ds) (l w k : ℕ)
    (s z : J × Cell X) (hs : P.touch s z) :
    (A.T l).sourceEdges w k (.inl s) (.inl z) = 0 ∧
    (A.D l).sink.edges w k (.inl s) (.inl z) = 0 :=
  ⟨(A.T l).source_core w k s z (h.2.2.2 l s z hs).1,
    (A.D l).sink.core_zero w k s z (h.2.2.2 l s z hs).2⟩

end Lines
end
end Erdos137.Scalar.Sink

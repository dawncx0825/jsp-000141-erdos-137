import ScalarRank
import ScalarRequest

/- Reading a list of filtered copies as a single row table.
A block uses one matrix simultaneously at all slots. Beyond its
last block, both envelopes are identically zero. -/
namespace Erdos137.Scalar.Sink
open Setting Finset
noncomputable section
variable {S C J U K : Type} [Field K] {N Z : ℕ}

namespace Request

def orderAt (R : Request S C U) (s : S) := R.sink.inlet (.inl s)

def emptyAt (P : Chart S C J U) (Z : ℕ) : Request S C U where
  tag := P.cell
  high _ := false
  H := 0
  L := 0
  Z := Z
  D := P.D
  mono := P.mono
  zero := P.zero
  le := le_rfl
  cap _ := Nat.zero_le _

def scores (T : ℕ → Request S C U) (n : ℕ) (s z : S) : ℝ :=
  ∑ l ∈ range n, ((T l).orderAt s:ℝ)*(T l).orderAt z

end Request

abbrev Row (K S : Type) [Field K] (N : ℕ) := S × ℕ → Submodule K (Space K N)

def InPlace (L : Row K S N) (f : Fin (2*N+1) → S → ℕ) : Prop :=
  ∃ A : Matrix (Fin 2) (Fin 2) K, A.det ≠ 0 ∧
    ∀ s, let q := fun i => f i s
         Monotone q ∧ ∀ m, L (s,m) = rowLevel A q m

def Stacked (ts : List (Row K S N)) (T : ℕ → Request S C U) : Prop :=
  (∀ j (hj : j < ts.length),
    InPlace ts[j] (fun i => (T (j*(2*N+1)+i.val)).orderAt)) ∧
  (∀ l, ts.length*(2*N+1) ≤ l → (T l).H = 0 ∧ (T l).L = 0)

def Supplied (L : Row K S N) (a : Request S C U → Prop) : Prop :=
  ∃ T : Fin (2*N+1) → Request S C U, (∀ i, a (T i)) ∧ InPlace L (fun i => (T i).orderAt)

theorem stack (ts : List (Row K S N)) (a : Request S C U → Prop)
    (R : Request S C U) (ha : a R) (hr : R.H = 0 ∧ R.L = 0)
    (hh : ∀ L ∈ ts, Supplied L a) :
    ∃ T : ℕ → Request S C U, (∀ l, a (T l)) ∧ Stacked ts T := by
  induction ts with
  | nil => exact ⟨fun _ => R,fun _ => ha,⟨fun j hj => by simp at hj,fun _ _ => hr⟩⟩
  | cons L ts ih =>
    obtain ⟨T,ht,hp,hz⟩ := ih (fun M h => hh _ (List.mem_cons_of_mem _ h))
    obtain ⟨B,hb,hi⟩ := hh L (List.mem_cons_self ..)
    let Q := fun l => if h : l < 2*N+1 then B ⟨l,h⟩ else T (l-(2*N+1))
    refine ⟨Q,?_,?_,?_⟩
    · intro l
      unfold Q
      split
      · exact hb _
      · exact ht _
    · intro j hj
      cases j with
      | zero => simpa only [List.getElem_cons_zero,zero_mul,zero_add,Q,dite_eq_left (Fin.isLt _)] using hi
      | succ j =>
        have h := hp j (by simpa using hj)
        have he (i : Fin (2*N+1)) : Q ((j+1)*(2*N+1)+i.val) = T (j*(2*N+1)+i.val) := by
          rw [Nat.succ_mul]
          unfold Q
          rw [dite_eq_right (by omega),show j*(2*N+1)+(2*N+1)+i.val-(2*N+1) =
            j*(2*N+1)+i.val by omega]
        simp only [List.getElem_cons_succ,he]
        exact h
    · intro l hl
      rw [List.length_cons,Nat.succ_mul] at hl
      unfold Q
      rw [dite_eq_right (by omega)]
      exact hz _ (by omega)

variable {ts : List (Row K S N)} {T : ℕ → Request S C U}

theorem Stacked.order (h : Stacked ts T) (j : ℕ) (hj : j < ts.length)
    (s : S) (i : Fin (2*N+1)) :
    (T (j*(2*N+1)+i.val)).orderAt s = ranks ts[j] s i := by
  obtain ⟨A,ha,he⟩ := h.1 j hj
  exact congrFun (ranks_eq _ s _ ha _ (he s).1 (he s).2).symm i

theorem Stacked.zero (h : Stacked ts T) (l : ℕ) (hl : ts.length*(2*N+1) ≤ l) (s : S) :
    (T l).orderAt s = 0 := by
  obtain ⟨hh,he⟩ := h.2 l hl
  simp [Request.orderAt,Request.sink,Flow.inlet,hh,he]

private theorem sumBlocks (f : ℕ → ℝ) (b k : ℕ) :
    ∑ a ∈ range (b*k), f a = ∑ j : Fin b, ∑ i : Fin k, f (j.val*k+i.val) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [Fin.sum_univ_eq_sum_range (fun i => f (b*k+i))]

private theorem sumEntries (ts : List (Row K S N)) (s z : S) :
    (ts.map prodCost).sum s z = ∑ j : Fin ts.length, prodCost ts[j.val] s z := by
  induction ts with
  | nil => simp
  | cons L ts ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,Pi.add_apply,ih,Fin.sum_univ_succ,
      Fin.val_zero,List.getElem_cons_zero,Fin.val_succ,List.getElem_cons_succ]

theorem Stacked.scores (h : Stacked ts T) (n : ℕ) (hn : ts.length*(2*N+1) ≤ n)
    (s z : S) : Request.scores T n s z = (ts.map prodCost).sum s z := by
  rw [Request.scores,← sum_subset (range_mono hn) (fun l _ hh => by
    rw [h.zero l (le_of_not_gt (mt mem_range.mpr hh)),Nat.cast_zero,zero_mul]),
    sumBlocks,sumEntries]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => by
    rw [h.order j.val j.isLt s i,h.order j.val j.isLt z i]))

end
end Erdos137.Scalar.Sink

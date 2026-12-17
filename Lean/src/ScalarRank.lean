import ScalarLinePrice

/- The order list of a slot is determined by its filtered dimensions.
Thus the same cost is read before and after metric approximation. -/
namespace Erdos137.Scalar.Sink
open Finset Module Setting
open scoped Classical
noncomputable section
variable {K S C J X : Type} [Field K] {N : ℕ}

def reads (L : S × ℕ → Submodule K (Space K N)) (s : S)
    (q : Fin (2*N+1) → ℕ) : Prop :=
  Monotone q ∧ ∀ m, finrank K (L (s,m)) = #{i | m ≤ q i}

def ranks (L : S × ℕ → Submodule K (Space K N)) (s : S) : Fin (2*N+1) → ℕ :=
  if h : ∃ q, reads L s q then h.choose else fun _ => 0

theorem reads.le {L : S × ℕ → Submodule K (Space K N)} {s : S}
    {q p : Fin (2*N+1) → ℕ} (hq : reads L s q) (hp : reads L s p) : q ≤ p := by
  intro i
  by_contra! h
  have he : ({j | q i ≤ p j} : Finset (Fin (2*N+1))) ⊂ ({j | q i ≤ q j} : Finset (Fin (2*N+1))) := by
    constructor
    · intro j hj
      have ht := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ j,hq.1 (le_of_not_ge fun h' => h.not_ge (ht.trans (hp.1 h')))⟩
    · exact fun hh => h.not_ge (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ i,le_rfl⟩))).2
  have hc := card_lt_card he
  rw [← hq.2,← hp.2] at hc
  exact (lt_irrefl _ hc)

theorem reads.eq {L : S × ℕ → Submodule K (Space K N)} {s : S}
    {q : Fin (2*N+1) → ℕ} (hq : reads L s q) : ranks L s = q := by
  have h : ∃ p, reads L s p := ⟨q,hq⟩
  rw [ranks,dite_eq_left h]
  exact le_antisymm (h.choose_spec.le hq) (hq.le h.choose_spec)

theorem ranks_eq (L : S × ℕ → Submodule K (Space K N)) (s : S)
    (A : Matrix (Fin 2) (Fin 2) K) (ha : A.det ≠ 0)
    (q : Fin (2*N+1) → ℕ) (hq : Monotone q) (hl : ∀ m, L (s,m) = rowLevel A q m) :
    ranks L s = q :=
  reads.eq ⟨hq,fun m => by rw [hl m,row_dimension A ha]⟩

def prodCost (L : S × ℕ → Submodule K (Space K N)) (s z : S) : ℝ :=
  ∑ i, (ranks L s i:ℝ) * ranks L z i

namespace Envelope
variable [DecidableEq J] {P : Chart S C J X} {B : Setting K S J} (H : Envelope P B)

def atTag (N : ℕ) (up : Bool) (j : J) (h k : ℕ) (x : S × ℕ) :=
  if B.tag x.1 = j then B.levels N h k x else
    if up then H.full.floorLevel N h x else H.full.ceilLevel N k x

theorem atTag_ranks (N : ℕ) (up : Bool) (j : J) (h k : ℕ) (s : S) :
    ranks (H.atTag N up j h k) s = H.line N up j h k s := by
  apply ranks_eq _ _ _ (B.det j)
  · by_cases he : B.tag s = j
    · intro i l hil
      simpa only [line,he,ite_true] using clipped_monotone N (B.t s) (B.a s) h k hil
    · intro i l _
      simp only [line,he,ite_false,le_refl]
  · intro m
    by_cases he : B.tag s = j
    · rw [show H.line N up j h k s = clipped N (B.t s) (B.a s) h k by funext i; simp [line,he]]
      simp [atTag,levels,he]
    · let q := if up then 2*N*B.t s-H.b (P.cell s)*h else 2*N*B.t s+H.b (P.cell s)*k
      have hq : H.line N up j h k s = fun _ => q := by funext i; simp [line,he,q]
      have hl : H.atTag N up j h k (s,m) = if m ≤ q then ⊤ else ⊥ := by
        cases up <;> simp [atTag,he,full,floorLevel,ceilLevel,q] <;> rfl
      rw [hq,hl]
      split
      · rename_i hm
        exact (row_top _ (B.det j) _ _ (fun _ => hm)).symm
      · rename_i hm
        exact (row_bot _ _ _ (fun _ => not_le.mp hm)).symm

end Envelope
end
end Erdos137.Scalar.Sink

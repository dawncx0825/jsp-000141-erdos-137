import GeomClock
import GeomAsyncRows

/- At absolute time q each live edge has two ports. Its input is on
   a sheet of level q and its output on a sheet of level q-1. A
   missing input is the final noise and a missing output is the
   empty prelude. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice WindowPrice.Mux Finset Cascade.Async
open scoped Classical BigOperators
variable {D : Type} [Fintype D] [DecidableEq D] {n q : ℕ} {I : Type}

abbrev Port (D : Type) [Fintype D] [DecidableEq D] (n q : ℕ) :=
  Moving (start (D := D) (n := n)) (n+2) q

def enter (c : I ↪ D) (n q : ℕ) : (↥(slice D n q) × I) ↪ Port D n q where
  toFun x := ⟨(rows c n q x,(x.1.val (c x.2)).castSucc),
    (level_path (c x.2) x.1.val).trans (mem_filter.mp x.1.property).2⟩
  inj' _ _ h := (rows c n q).injective (congrArg (fun p => p.val.1) h)

def leave (c : I ↪ D) (n q : ℕ) : (↥(slice D n q) × I) ↪ Port D n (q+1) where
  toFun x := ⟨(rows c n q x,(x.1.val (c x.2)).succ), by
    change start (path (c x.2) x.1.val) + ((x.1.val (c x.2)).val+1) = q+1
    rw [← Nat.add_assoc,level_path,(mem_filter.mp x.1.property).2]⟩
  inj' _ _ h := (rows c n q).injective (congrArg (fun p => p.val.1) h)

theorem enter_iff (c : I ↪ D) (p : Port D n q) :
    p ∈ Set.range (enter c n q) ↔ p.val.1.1 ∈ Set.range c ∧ p.val.2.val ≤ n := by
  constructor
  · rintro ⟨⟨s,i⟩,rfl⟩
    exact ⟨⟨i,rfl⟩,Nat.le_of_lt_succ (s.val (c i)).isLt⟩
  · rintro ⟨⟨i,hi⟩,hj⟩
    let j : Fin (n+1) := ⟨p.val.2.val,Nat.lt_succ_of_le hj⟩
    have hs : page p.val.1 j ∈ slice D n q :=
      mem_filter.mpr ⟨mem_univ _,(level_page p.val.1 j).trans p.property⟩
    refine ⟨(⟨page p.val.1 j,hs⟩,i),Subtype.ext (Prod.ext ?_ ?_)⟩
    · change path (c i) (page p.val.1 j) = p.val.1
      rw [hi,path_page]
    · change (page p.val.1 j (c i)).castSucc = p.val.2
      rw [hi,page_coord]
      rfl

theorem leave_iff (c : I ↪ D) (p : Port D n (q+1)) :
    p ∈ Set.range (leave c n q) ↔ p.val.1.1 ∈ Set.range c ∧ 0 < p.val.2.val := by
  constructor
  · rintro ⟨⟨s,i⟩,rfl⟩
    exact ⟨⟨i,rfl⟩,Nat.succ_pos _⟩
  · rintro ⟨⟨i,hi⟩,hj⟩
    let j : Fin (n+1) := ⟨p.val.2.val-1,by omega⟩
    have hs : page p.val.1 j ∈ slice D n q := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [level_page]
      have := p.property
      dsimp [j]
      omega
    refine ⟨(⟨page p.val.1 j,hs⟩,i),Subtype.ext (Prod.ext ?_ ?_)⟩
    · change path (c i) (page p.val.1 j) = p.val.1
      rw [hi,path_page]
    · change (page p.val.1 j (c i)).succ = p.val.2
      rw [hi,page_coord]
      exact Fin.ext (Nat.sub_add_cancel hj)

theorem initial_only (p : Port D n 0) : p.val.2.val = 0 :=
  by have := p.property; omega

end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.enter_iff
#print axioms Erdos137.Relative.Multiplex.Clock.leave_iff

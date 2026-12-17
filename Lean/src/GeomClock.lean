import GeomNominal

/- Simultaneous levels on the rectangular window protocol.
   A column starts at the sum of the other coordinates. Inside a
   level, the pairs (sheet, marked band) index disjoint rows.
   Terminal noise uses the next level in that column. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice WindowPrice.Mux Finset
open scoped Classical BigOperators

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

abbrev Path (D : Type) (n : ℕ) := Σ i : D, Fiber n i

def level (s : WindowProtocol D n) : ℕ := ∑ i, (s i).val
def last (D : Type) [Fintype D] (n : ℕ) := Fintype.card D * n

omit [DecidableEq D] in
theorem level_le (s : WindowProtocol D n) : level s ≤ last D n := by
  exact (sum_le_sum (s := univ) fun i _ => Nat.le_of_lt_succ (s i).isLt).trans_eq
    (by simp [last])

def start (p : Path D n) := level (line p.1 (0,p.2))
def page (p : Path D n) (i : Fin (n+1)) := line p.1 (i,p.2)
def path (i : D) (s : WindowProtocol D n) : Path D n := ⟨i, ((line i).symm s).2⟩

theorem level_page (p : Path D n) (j : Fin (n+1)) : level (page p j) = start p + j.val := by
  unfold start page level
  conv_lhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ p.1]
  conv_rhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ p.1]
  simp [line,add_comm]
  exact sum_congr rfl fun k _ => by simp [k.property]

omit [Fintype D] in
theorem page_coord (p : Path D n) (j : Fin (n+1)) : page p j p.1 = j := by simp [page,line]

omit [Fintype D] in
theorem page_path (i : D) (s : WindowProtocol D n) : page (path i s) (s i) = s := by
  obtain ⟨⟨j,f⟩,rfl⟩ := (line i).surjective s
  change line i ((line i (j,f)) i, ((line i).symm (line i (j,f))).2) = _
  rw [Equiv.symm_apply_apply,show line i (j,f) i = j by simp [line]]

omit [Fintype D] in
theorem path_page (p : Path D n) (j : Fin (n+1)) : path p.1 (page p j) = p := by
  simp [path,page]

theorem level_path (i : D) (s : WindowProtocol D n) : start (path i s) + (s i).val = level s := by
  rw [← level_page,page_path]

theorem end_le (p : Path D n) : start p + n ≤ last D n := by
  simpa only [level_page,Fin.val_last] using level_le (page p (Fin.last n))

theorem page_unique {i j : D} {s t : WindowProtocol D n}
    (h : level s = level t) (e : path i s = path j t) : s = t := by
  have hf : i = j := congrArg Sigma.fst e
  subst j
  have hk : s i = t i := by
    have hs := level_path i s
    rw [e,h] at hs
    exact Fin.ext (Nat.add_left_cancel (hs.trans (level_path i t).symm))
  calc
    s = page (path i s) (s i) := (page_path i s).symm
    _ = t := by rw [e,hk,page_path]

def slice (D : Type) [Fintype D] [DecidableEq D] (n a : ℕ) := univ.filter fun s : WindowProtocol D n => level s = a

def rows {I : Type} (c : I ↪ D) (n a : ℕ) : (↥(slice D n a) × I) ↪ Path D n where
  toFun x := path (c x.2) x.1.val
  inj' := by
    rintro ⟨s,i⟩ ⟨t,j⟩ h
    have hs := (mem_filter.mp s.property).2
    have ht := (mem_filter.mp t.property).2
    exact Prod.ext (Subtype.ext (page_unique (hs.trans ht.symm) h)) (c.injective (congrArg Sigma.fst h))

theorem occurs {I : Type} (c : I ↪ D) {a : ℕ} (p : Path D n)
    (hp : p.1 ∈ Set.range c) :
    p ∈ Set.range (rows c n a) ↔ start p ≤ a ∧ a ≤ start p + n := by
  constructor
  · rintro ⟨⟨s,i⟩,rfl⟩
    have e := level_path (c i) s.val
    rw [(mem_filter.mp s.property).2] at e
    change start (path (c i) s.val) ≤ a ∧ a ≤ start (path (c i) s.val) + n
    omega
  · rintro ⟨h₁,h₂⟩
    obtain ⟨i,hi⟩ := hp
    let j : Fin (n+1) := ⟨a-start p,by omega⟩
    have hs : page p j ∈ slice D n a :=
      mem_filter.mpr ⟨mem_univ _,by rw [level_page]; dsimp [j]; omega⟩
    refine ⟨(⟨page p j,hs⟩,i),?_⟩
    change path (c i) (page p j) = p
    rw [hi,path_page]

omit [DecidableEq D] in
theorem offset (s : WindowProtocol D n) :
    gridOffset s = ((n+1:ℕ):ℝ)+1+(Fintype.card D:ℝ)*(n+1:ℕ)-level s := by
  simp [gridOffset,level,sum_sub_distrib]
  ring

omit [DecidableEq D] in
theorem common_time {s t : WindowProtocol D n} (h : level s = level t) :
    gridOffset s = gridOffset t := by rw [offset,offset,h]

end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.rows
#print axioms Erdos137.Relative.Multiplex.Clock.occurs
#print axioms Erdos137.Relative.Multiplex.Clock.common_time

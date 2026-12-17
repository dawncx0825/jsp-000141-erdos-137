import GeomNodeNorm

/- Direct sums of Hermite nodes on a subset of the rows. Unoccupied
   rows have zero C, identity T, and zero local charge for zero input. -/
noncomputable section
namespace Erdos137.Relative.Hermite.Layer
open Finset
open scoped Classical BigOperators ComplexConjugate
variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J] (e : S × I ↪ J)

def idle := (univ.image e)ᶜ

theorem sum_rows (f : J → ℝ) :
    (∑ j, f j) = (∑ s, ∑ i, f (e (s,i))) + ∑ j ∈ idle e, f j := by
  rw [← sum_add_sum_compl (univ.image e) f,sum_image e.injective.injOn,Fintype.sum_prod_type]
  rfl

theorem inactive {j : J} (h : j ∈ idle e) (s : S) (i : I) : j ≠ e (s,i) := by
  exact fun he => (mem_compl.mp h) (mem_image.mpr ⟨(s,i),mem_univ _,he.symm⟩)

theorem row_cases (j : J) : (∃ s i, j = e (s,i)) ∨ j ∈ idle e := by
  by_cases h : j ∈ univ.image e
  · obtain ⟨⟨s,i⟩,_,he⟩ := mem_image.mp h
    exact Or.inl ⟨s,i,he.symm⟩
  · exact Or.inr (mem_compl.mpr h)

def view (x : Vec J) (s : S) : Vec I := fun i => x (e (s,i))

def scatter (x : S → Vec I) : Vec J :=
  fun j => ∑ s, ∑ i, if j = e (s,i) then x s i else 0

omit [Fintype J] in
theorem scatter_at (x : S → Vec I) (s : S) (i : I) : scatter e x (e (s,i)) = x s i := by
  unfold scatter
  rw [sum_eq_single s]
  · simp [e.injective.eq_iff]
  · intro t _ ht
    simp [e.injective.eq_iff,ht.symm]
  · simp

omit [Fintype J] in
theorem view_scatter (x : S → Vec I) (s : S) : view e (scatter e x) s = x s :=
  funext fun _ => scatter_at ..

theorem scatter_idle (x : S → Vec I) {j : J} (h : j ∈ idle e) : scatter e x j = 0 := by
  simp [scatter,inactive e h]

def block (M : S → Mat I) (d : ℂ) : Mat J := fun j k =>
  scatter e (fun s i => ∑ a, if k = e (s,a) then M s i a else 0) j +
    if j ∈ idle e ∧ j = k then d else 0

theorem block_at (M : S → Mat I) (d : ℂ) (s : S) (i : I) (k : J) :
    block e M d (e (s,i)) k = ∑ a, if k = e (s,a) then M s i a else 0 := by
  have hn : e (s,i) ∉ idle e := fun h => inactive e h s i rfl
  simp [block,scatter_at,hn]

theorem block_idle (M : S → Mat I) (d : ℂ) {j : J} (h : j ∈ idle e) (k : J) :
    block e M d j k = if j = k then d else 0 := by
  rw [block,scatter_idle e _ h]
  simp [h]

theorem block_view (M : S → Mat I) (d : ℂ) (x : Vec J) (s : S) :
    view e (run (block e M d) x) s = run (M s) (view e x s) := by
  funext i
  simp only [view,run_act,act,block_at,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem block_apply_idle (M : S → Mat I) (d : ℂ) (x : Vec J) {j : J} (h : j ∈ idle e) :
    run (block e M d) x j = d * x j := by
  simp [run_act,act,block_idle e M d h,ite_mul]

theorem block_sym {M : S → Mat I} (d : ℂ) (hs : ∀ s, Sym (M s)) : Sym (block e M d) := by
  intro j k
  rcases row_cases e j with ⟨s,i,rfl⟩|hj <;> rcases row_cases e k with ⟨t,a,rfl⟩|hk
  · rw [block_at,block_at]
    by_cases h : s = t
    · subst t; simp [e.injective.eq_iff,hs s i a]
    · simp [e.injective.eq_iff,h,Ne.symm h]
  · simp [block_at,block_idle e M d hk,inactive e hk]
  · simp [block_at,block_idle e M d hj,inactive e hj]
  · rw [block_idle e M d hj,block_idle e M d hk]
    by_cases h : j = k
    · simp [h]
    · simp [h,Ne.symm h]

theorem block_flip (M : S → Mat I) (d : ℂ) :
    flip (block e M d) = block e (fun s => flip (M s)) (conj d) := by
  funext j k
  rcases row_cases e j with ⟨s,i,rfl⟩|h
  · simp [flip,block_at,apply_ite]
  · by_cases h' : j = k
    · subst k; simp [flip,block_idle e _ _ h]
    · simp [flip,block_idle e _ _ h,h']

theorem dot_rows (x y : Vec J) :
    dot x y = (∑ s, dot (view e x s) (view e y s)) + ∑ j ∈ idle e, (x j * y j).re :=
  sum_rows e _

theorem gram (N : S → Node I) (x y : Vec J) :
    dot (run (block e (fun s => (N s).T) 1) x) (run (flip (block e (fun s => (N s).T) 1)) y) =
    dot x y - dot (run (block e (fun s => (N s).C) 0) x)
      (run (flip (block e (fun s => (N s).C) 0)) y) := by
  simp only [block_flip,map_one,map_zero]
  rw [dot_rows e,dot_rows e x,dot_rows e (run (block e (fun s => (N s).C) 0) x)]
  simp only [block_view,Node.gram,sum_sub_distrib]
  have ht (M : S → Mat I) (d : ℂ) (f : S → Mat I) :
      (∑ j ∈ idle e, (run (block e M d) x j * run (block e f d) y j).re) =
      ∑ j ∈ idle e, (d * x j * (d * y j)).re := by
    exact sum_congr rfl fun j h => by rw [block_apply_idle e _ _ _ h,block_apply_idle e _ _ _ h]
  rw [ht,ht]
  simp only [one_mul,zero_mul,Complex.zero_re,sum_const_zero,add_zero]
  ring

theorem injective (N : S → Node I) (x : Vec J)
    (h : run (block e (fun s => (N s).T) 1) x = 0) : x = 0 := by
  funext j
  rcases row_cases e j with ⟨s,i,rfl⟩|hj
  · have hx : run (N s).T (view e x s) = run (N s).T 0 := by
      rw [← block_view e (fun s => (N s).T) 1 x s,h,map_zero]
      rfl
    exact congrFun ((N s).injective_T hx) i
  · have hx := congrFun h j
    rw [block_apply_idle e _ _ _ hj,one_mul] at hx
    exact hx

theorem contracting (N : S → Node I) : Strict (block e (fun s => (N s).C) 0) := by
  intro x hx
  have ht : run (block e (fun s => (N s).T) 1) x ≠ 0 := fun he => hx (injective e N x he)
  have hi := gram e N x (bar x)
  rw [run_flip,run_flip,bar_bar,dot_bar,dot_bar,dot_bar] at hi
  have hp : 0 < energy (run (block e (fun s => (N s).T) 1) x) := by
    rw [← size_sq]
    exact sq_pos_of_pos (size_pos ht)
  rw [energy,dot_bar] at hp
  simp only [run_act] at hi hp
  linarith only [hi,hp]

def node (N : S → Node I) : Node J where
  C := block e (fun s => (N s).C) 0
  T := block e (fun s => (N s).T) 1
  sym := block_sym e _ fun s => (N s).sym
  strict := contracting e N
  gram := gram e N

theorem local_sum (N : S → Node I) (h : S → Vec I) :
    (node e N).localCost (scatter e h) = ∑ s, (N s).localCost (h s) := by
  change energy (scatter e h) -
    dot (scatter e h) (run (block e (fun s => (N s).C) 0) (scatter e h)) = _
  rw [energy,dot_rows e,dot_rows e (scatter e h)]
  have hb (x : Vec J) (s : S) : view e (bar x) s = bar (view e x s) := rfl
  have hz (x : Vec J) : (∑ j ∈ idle e, (scatter e h j * x j).re) = 0 :=
    sum_eq_zero fun j hj => by rw [scatter_idle e _ hj,zero_mul,Complex.zero_re]
  simp only [block_view,hb,view_scatter,hz,add_zero,Node.localCost,energy,sum_sub_distrib]
end Erdos137.Relative.Hermite.Layer
#print axioms Erdos137.Relative.Hermite.Layer.node
#print axioms Erdos137.Relative.Hermite.Layer.local_sum

import ScalarFrameDirected
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/- S §7.6. The first nonzero coordinate of a vector in a growing row
space determines when that pivot first becomes available. Summing this
filtration by parts computes the gain from the opposite pivots. -/
namespace Erdos137.Scalar.Frame.Polar
open Module Finset Submodule LinearMap
open scoped Classical
noncomputable section
variable {E : Type} [Field E] {n : ℕ}

def tailSpace (E : Type) [Field E] (n k : ℕ) : Submodule E (Fin n → E) :=
  kernelHead (fun i => LinearMap.proj i) (fun i => i.val < k)

def headSpace (E : Type) [Field E] (n k : ℕ) : Submodule E (Fin n → E) :=
  kernelHead (fun i => LinearMap.proj i) (fun i => k ≤ i.val)

def admits (V : Submodule E (Fin n → E)) (i : Fin n) := ∃ x ∈ V, First i x

def dim (V : Submodule E (Fin n → E)) : ℝ := finrank E V

variable (V : Submodule E (Fin n → E))

theorem tail_zero : tailSpace E n 0 = ⊤ :=
  top_unique fun _ _ i hi => False.elim (Nat.not_lt_zero i hi)

theorem tail_n : tailSpace E n n = ⊥ := by
  apply bot_unique
  intro x hx
  exact show x = 0 from funext fun i => hx i i.isLt

theorem head_n : headSpace E n n = ⊤ :=
  top_unique fun _ _ i hi => False.elim ((not_le.mpr i.isLt) hi)

theorem tail_step (i : Fin n) :
    (if admits V i then (1:ℝ) else 0) =
      dim (V ⊓ tailSpace E n i.val) - dim (V ⊓ tailSpace E n (i.val+1)) := by
  let f : (Fin n → E) →ₗ[E] E := LinearMap.proj i
  let W := V ⊓ tailSpace E n i.val
  let H := V ⊓ tailSpace E n (i.val+1)
  have he : W ⊓ LinearMap.ker f = H := by
    apply le_antisymm
    · rintro x ⟨⟨hx,h⟩,hz⟩
      refine ⟨hx,fun j hj => ?_⟩
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with a|a
      · have : j = i := Fin.ext a
        subst j
        exact hz
      exact h j a
    rintro x ⟨hx,h⟩
    exact ⟨⟨hx,fun j hj => h j (by omega)⟩,h i (by omega)⟩
  have hr := (f.comp W.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq W,map_comap_subtype,he] at hr
  change _ = (finrank E W:ℝ) - finrank E H
  rw [← hr,Nat.cast_add,add_sub_cancel_right]
  by_cases h : admits V i
  · obtain ⟨x,hx,h1,hz⟩ := h
    have hu : W.map f = ⊤ := by
      apply top_unique
      intro y _
      refine ⟨y • x,Submodule.smul_mem _ _ ⟨hx,fun j hj => hz j hj⟩,?_⟩
      change y * x i = y
      rw [h1,mul_one]
    rw [hu,finrank_top,Module.finrank_self,Nat.cast_one]
    exact ite_eq_left ⟨x,hx,h1,hz⟩
  have hu : W.map f = ⊥ := by
    apply bot_unique
    rintro _ ⟨x,⟨hx,hz⟩,rfl⟩
    change x i = 0
    by_contra hn
    exact h ⟨(x i)⁻¹ • x,V.smul_mem _ hx,inv_mul_cancel₀ hn,fun j hj => by
      change (x i)⁻¹*x j = 0
      rw [show x j = 0 from hz j hj,mul_zero]⟩
  rw [hu,finrank_bot,Nat.cast_zero,ite_eq_right h]

theorem first_count :
    (∑ i, if admits V i then (1:ℝ) else 0) = dim V := by
  simp_rw [tail_step]
  let f := fun j => dim (V ⊓ tailSpace E n j)
  rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1))]
  have hh : (∑ j ∈ range n, (f j - f (j+1))) = -(f n - f 0) := by
    rw [← sum_range_sub f n,← sum_neg_distrib]
    simp
  rw [hh]
  unfold f
  rw [tail_zero,tail_n,inf_top_eq,inf_bot_eq]
  simp [dim]

theorem admits_head (k : ℕ) (i : Fin n) :
    admits (headSpace E n k) i ↔ i.val < k := by
  constructor
  · rintro ⟨x,hx,hi,_⟩
    exact lt_of_not_ge fun h => one_ne_zero (hi.symm.trans (hx i h))
  intro h
  exact ⟨Pi.single i 1,fun j hj => Pi.single_eq_of_ne (show j ≠ i by intro e; subst j; omega) _,
    Pi.single_eq_same ..,fun j hj => Pi.single_eq_of_ne hj.ne _⟩

theorem head_mono : Monotone (headSpace E n) :=
  fun _ _ h _ hx j hj => hx j (h.trans hj)

theorem supplied (i : Fin n) :
    ∃ k, admits (V ⊔ headSpace E n k) i := by
  obtain ⟨x,hx,h⟩ := (admits_head (E:=E) (i.val+1) i).mpr (Nat.lt_succ_self _)
  exact ⟨_,x,show x ∈ V ⊔ headSpace E n (i.val+1) from (le_sup_right : headSpace E n (i.val+1) ≤ V ⊔ headSpace E n (i.val+1)) hx,h⟩

def birth (i : Fin n) := Nat.find (supplied V i)

theorem birth_iff (k : ℕ) (i : Fin n) :
    birth V i ≤ k ↔ admits (V ⊔ headSpace E n k) i := by
  refine ⟨fun h => ?_,Nat.find_min' (supplied V i)⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec (supplied V i)
  exact ⟨x,sup_le_sup_left (head_mono h) V hx,he⟩

theorem birth_le (i : Fin n) : birth V i ≤ i.val+1 := by
  apply (birth_iff V _ i).mpr
  obtain ⟨x,hx,h⟩ := (admits_head (E:=E) (i.val+1) i).mpr (Nat.lt_succ_self _)
  exact ⟨x,(le_sup_right : headSpace E n (i.val+1) ≤ V ⊔ headSpace E n (i.val+1)) hx,h⟩

theorem picked :
    ∃ f : Fin n → Fin n → E, LinearIndependent E f ∧
      ∀ i, First i (f i) ∧ f i ∈ V ⊔ headSpace E n (birth V i) := by
  choose f hf hg using fun i => (birth_iff V _ i).mp le_rfl
  have hh : HasLeaders (fun i : Fin n => LinearMap.proj i) f :=
    ⟨fun i => (hg i).1.trans_ne one_ne_zero,fun i j hj => (hg i).2 j hj⟩
  exact ⟨f,hh.independent,fun i => ⟨hg i,hf i⟩⟩

def residue (k : ℕ) := dim V - dim (V ⊓ headSpace E n k)

theorem available (k : ℕ) :
    (∑ i, ((if birth V i ≤ k then (1:ℝ) else 0) - (if i.val+1 ≤ k then 1 else 0))) =
      residue V k := by
  rw [sum_sub_distrib]
  have ht : ∀ i : Fin n, i.val+1 ≤ k ↔ admits (headSpace E n k) i :=
    fun i => (admits_head _ _).symm
  simp_rw [birth_iff,ht,first_count]
  have h := Submodule.finrank_sup_add_finrank_inf_eq V (headSpace E n k)
  have h' : dim (V ⊔ headSpace E n k) + dim (V ⊓ headSpace E n k) =
      dim V + dim (headSpace E n k) := by unfold dim; exact_mod_cast h
  unfold residue
  linarith only [h']

theorem weight_sum (d : ℕ → ℝ) (a : ℕ) (ha : a ≤ n) :
    (∑ k ∈ range n, (if a ≤ k then (1:ℝ) else 0) * (d k - d (k+1))) = d a - d n := by
  let f (k : ℕ) := d (max a k)
  calc
    _ = ∑ k ∈ range n, -(f (k+1) - f k) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases h : a ≤ k
      · simp [f,h,h.trans (Nat.le_succ k)]
      simp [f,h,max_eq_left (show k+1 ≤ a by omega),max_eq_left (not_le.mp h).le]
    _ = _ := by rw [sum_neg_distrib,sum_range_sub]; simp [f,ha]

theorem gain_sum (d : ℕ → ℝ) :
    (∑ i : Fin n, (d (birth V i) - d (i.val+1))) =
      ∑ j ∈ range n, (d 0-d (j+1)) *
        (dim (V ⊓ headSpace E n (j+1)) - dim (V ⊓ headSpace E n j)) := by
  let f (k : ℕ) := (d 0-d k)*residue V k
  have ht : (∑ j ∈ range n, (f (j+1) - f j)) = 0 := by
    rw [sum_range_sub]
    simp [f,residue,head_n]
  calc
    _ = ∑ i : Fin n, ∑ k ∈ range n,
        ((if birth V i ≤ k then (1:ℝ) else 0) - (if i.val+1 ≤ k then 1 else 0)) *
          (d k - d (k+1)) := by
      refine sum_congr rfl fun i _ => ?_
      simp_rw [sub_mul,sum_sub_distrib,weight_sum d _ (show i.val+1 ≤ n from i.isLt),
        weight_sum d _ ((birth_le V i).trans i.isLt)]
      ring
    _ = ∑ k ∈ range n, residue V k * (d k - d (k+1)) := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => by rw [← sum_mul,available]
    _ = _ := by
      rw [← add_zero (∑ j ∈ range n, (d 0-d (j+1)) *
        (dim (V ⊓ headSpace E n (j+1)) - dim (V ⊓ headSpace E n j))),
        ← ht,← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      unfold f residue
      ring

theorem simultaneous (d : ℕ → ℝ) (hd : Antitone d) (hn : ∀ i, 0 ≤ d i) :
    ∃ (f : Fin n → Fin n → E) (w : Fin n → ℝ), LinearIndependent E f ∧
    (∀ i, First i (f i) ∧ f i ∈ V ⊔ headSpace E n (birth V i) ∧
      w i = d (birth V i) ∧ d (i.val+1) ≤ w i ∧ w i ≤ d 0 ∧
      0 ≤ (w i-d (i.val+1))/2 ∧ (w i-d (i.val+1))/2 ≤ d 0/2) ∧
    (∑ i, (w i-d (i.val+1))/2) = (∑ j ∈ range n, (d 0-d (j+1)) *
      (dim (V ⊓ headSpace E n (j+1)) - dim (V ⊓ headSpace E n j)))/2 := by
  obtain ⟨f,hf,hg⟩ := picked V
  refine ⟨f,fun i => d (birth V i),hf,fun i => ?_,?_⟩
  · have h := hd (birth_le V i)
    have h' := hd (Nat.zero_le (birth V i))
    exact ⟨(hg i).1,(hg i).2,rfl,h,h',by linarith only [h],by linarith only [h',hn (i.val+1)]⟩
  rw [← sum_div,gain_sum]

end
end Erdos137.Scalar.Frame.Polar


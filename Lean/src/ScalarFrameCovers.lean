import ScalarFrameProductSweep

namespace Erdos137.Scalar.Frame.Polar
open Finset NumberField Matrix Erdos137.Price Erdos137.Up Erdos137.Relative
open scoped Classical BigOperators
noncomputable section
variable {J N : Type} [DecidableEq J] [Fintype J] [DecidableEq N] {h k n : ℕ}

def Covers (A : Matrix (Fin h) N ℂ) (s : N → Prop) : Prop :=
  ∃ f : Fin h → N, Function.Injective f ∧ (∀ j, s j ↔ j ∈ Set.range f) ∧
    ∀ i j, A i j = if j = f i then 1 else 0

theorem Covers.stack {A : Matrix (Fin h) N ℂ} {B : Matrix (Fin k) N ℂ}
    {s t u : N → Prop} (ha : Covers A s) (hb : Covers B t) (hd : ∀ i, s i → ¬ t i)
    (hu : ∀ i, u i ↔ s i ∨ t i) : Covers (Up.stack A B) u := by
  obtain ⟨f,hf,hfs,he⟩ := ha
  obtain ⟨g,hg,hgs,he'⟩ := hb
  let v : Fin h ⊕ Fin k → N := Sum.elim f g
  have hx (i j) : f i ≠ g j := by
    intro hj
    exact hd (g j) ((hfs _).mpr ⟨i,hj⟩) ((hgs _).mpr ⟨j,rfl⟩)
  have hv : Function.Injective v := by
    rintro (i|i) (j|j) hij
    · exact congrArg Sum.inl (hf hij)
    · exact (hx i j hij).elim
    · exact (hx j i hij.symm).elim
    · exact congrArg Sum.inr (hg hij)
  refine ⟨v ∘ finSumFinEquiv.symm,hv.comp finSumFinEquiv.symm.injective,?_,?_⟩
  · intro j
    rw [hu,hfs,hgs,Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
    constructor
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr i,rfl⟩
    rintro ⟨i|i,rfl⟩
    · exact .inl ⟨i,rfl⟩
    · exact .inr ⟨i,rfl⟩
  intro i j
  unfold Up.stack
  rw [submatrix_apply,id_eq,Function.comp_apply]
  cases finSumFinEquiv.symm i
  · exact he _ _
  · exact he' _ _

theorem covers_main :
    Covers (embedMain J (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ))
      (fun j => part j = none) := by
  refine ⟨Sum.inl,Sum.inl_injective,?_,?_⟩
  · rintro (j|j) <;> simp [part]
  intro i j
  cases j <;> simp [embedMain,Matrix.one_apply,eq_comm]

theorem covers_scalar (j : J) :
    Covers (unitRow J (Fin (n+1)) j) (fun k => part k = some j) := by
  refine ⟨fun _ => Sum.inr j,fun _ _ _ => Subsingleton.elim ..,?_,?_⟩
  · rintro (l|l) <;> simp [part,Set.mem_range,eq_comm]
  intro i l
  cases l <;> simp [unitRow]

variable (o : Option J → ℕ)
theorem covers_prev (b : Option J) :
    Covers (Up.pick (prevMap o b) (Fin (n+1)))
      (Sum.elim (fun _ => False) (fun j => o (some j) < o b)) := by
  refine ⟨fun i => .inr (prevMap o b i),fun _ _ h => (prevMap o b).injective (Sum.inr.inj h),?_,?_⟩
  · rintro (i|j)
    · simp [Set.mem_range]
    constructor
    · intro h
      refine ⟨Fintype.equivFin (prev o b) ⟨j,h⟩,?_⟩
      exact congrArg (fun p : prev o b => (Sum.inr (α:=Fin (n+1)) p.val))
        ((Fintype.equivFin (prev o b)).symm_apply_apply ⟨j,h⟩)
    rintro ⟨i,hi⟩
    rw [← Sum.inr.inj hi]
    exact ((Fintype.equivFin (prev o b)).symm i).property
  intro i j
  cases j <;> simp [Up.pick]

theorem covers_earlier (j : J) :
    Covers (earlier (prevMap o (some j)) n (decide (o none < o (some j)))).2
      (fun x => o (part x) < o (some j)) := by
  by_cases hl : o none < o (some j)
  · rw [decide_eq_true hl]
    refine (covers_prev o (n:=n) (some j)).stack covers_main ?_ ?_
    · rintro (i|i) <;> simp [part]
    rintro (i|i) <;> simp [part,hl]
  rw [decide_eq_false hl]
  have he : (fun x : Coordinates n J => o (part x) < o (some j)) =
      Sum.elim (fun _ => False) (fun l => o (some l) < o (some j)) := by
    funext x
    cases x <;> simp [part,hl]
  rw [he]
  exact covers_prev o (some j)

end
end Erdos137.Scalar.Frame.Polar

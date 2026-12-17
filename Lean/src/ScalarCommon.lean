import ScalarIndexed

/- Actual representatives, chosen once at their greatest order, work
at all levels and for the same common flag at every slot. -/
namespace Erdos137.Scalar
open Module Submodule LinearMap
noncomputable section
variable {K V U S : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

theorem Path.common {L : S × ℕ → Submodule K U} {xs : List (S × ℕ → Submodule K V)}
    (p : Path L ⊤ ⊥ xs) :
    ∃ F : ℕ → Submodule K U, ∃ f : ℕ → U →ₗ[K] V, F 0 = ⊥ ∧ F xs.length = ⊤ ∧
      (∀ j < xs.length, (∀ v, ∃ x ∈ F (j+1), f j x = v) ∧ F (j+1) ⊓ ker (f j) = F j) ∧
      ∀ (s : S), Antitone (fun m => L (s,m)) →
      ∀ (I : Type) [Fintype I] (q : ℕ → I → ℕ) (v : ℕ → I → V),
      (∀ j < xs.length, Adapted (fun m => leafAt xs j (s,m)) (q j) (v j)) →
      ∃ w : ℕ → I → U, (∀ j < xs.length, ∀ i,
        w j i ∈ L (s,q j i) ∧ w j i ∈ F (j+1) ∧ f j (w j i) = v j i) ∧
      ∀ m : ℕ, let y : (Σ j : Fin xs.length, {i : I // m ≤ q j.val i}) → U :=
          fun a => w a.1.val a.2.val
        span K (Set.range y) = L (s,m) ∧ LinearIndependent K y := by
  obtain ⟨F,f,hz,ht,hf⟩ := p.indexed
  refine ⟨F,f,hz,ht,fun j hj => ⟨(hf j hj).1,(hf j hj).2.1⟩,?_⟩
  intro s hl I inst q v hv
  have hw0 (j : ℕ) (i : I) : ∃ x, j < xs.length →
      x ∈ L (s,q j i) ∧ x ∈ F (j+1) ∧ f j x = v j i := by
    by_cases hj : j < xs.length
    · have hm : v j i ∈ (F (j+1) ⊓ L (s,q j i)).map (f j) := by
        rw [(hf j hj).2.2]
        exact (hv j hj).mem i
      obtain ⟨x,⟨hx,hx'⟩,he⟩ := hm
      exact ⟨x,fun _ => ⟨hx',hx,he⟩⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose w hw using hw0
  refine ⟨w,fun j hj i => hw j i hj,?_⟩
  intro m
  let rows (j : ℕ) : {i : I // m ≤ q j i} → U := fun i => w j i.val
  have hm (j : ℕ) (hj : j < xs.length) (i : {i : I // m ≤ q j i}) :
      rows j i ∈ L (s,m) ⊓ F (j+1) :=
    ⟨hl i.property (hw j i.val hj).1,(hw j i.val hj).2.1⟩
  have he (j : ℕ) (hj : j < xs.length) :=
    layer_lift (L := fun n => L (s,n)) (m := m) (f := f j) (w := rows j)
      (hf j hj).2.1 (hm j hj)
      (by
        have hh : f j ∘ rows j = fun i => v j i.val :=
          funext (fun i => (hw j i.val hj).2.2)
        rw [hh,(hf j hj).2.2]
        exact (hv j hj m).1)
      (by
        have hh : f j ∘ rows j = fun i => v j i.val :=
          funext (fun i => (hw j i.val hj).2.2)
        rw [hh]
        exact (hv j hj m).2)
  exact lift_basis F (L (s,m)) xs.length hz
    (fun j hj => (hf j hj).2.1 ▸ inf_le_left) ht _ rows hm
    (fun j hj => (he j hj).1) (fun j hj => (he j hj).2)

end
end Erdos137.Scalar

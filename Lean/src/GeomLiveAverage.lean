import GeomLiveRecipe

/- Marginal distribution of all the seed slots on one actual sheet.
   No independence assumption on different sheets is used. -/
noncomputable section
namespace Erdos137.Relative.Joint.Noise
open Finset
open scoped Classical BigOperators

variable {I X Ω J K : Type} [Fintype I] [Fintype X] [Fintype Ω] [Fintype J] [Fintype K]
  [Nonempty Ω] [Nonempty X]

def switchSlots (f : I ↪ J) (a : I → Ω) (b : J → Ω) (j : J) :=
  if h : ∃ i, f i = j then a h.choose else b j

omit [Fintype Ω] [Fintype J] [Nonempty Ω] in
theorem switch_at (f : I ↪ J) (a : I → Ω) (b : J → Ω) (i : I) :
    switchSlots f a b (f i) = a i := by
  have h : ∃ k, f k = f i := ⟨i,rfl⟩
  rw [switchSlots,dite_eq_left h,f.injective h.choose_spec]

def exchange (f : I ↪ J) : ((I → Ω) × (J → Ω)) ≃ ((I → Ω) × (J → Ω)) :=
  Function.Involutive.toPerm
    (fun s => (s.2 ∘ f,switchSlots f s.1 s.2))
    (by
      rintro ⟨a,b⟩
      refine Prod.ext (funext (switch_at f a b)) ?_
      funext j
      change switchSlots f (b ∘ f) (switchSlots f a b) j = b j
      by_cases h : ∃ i, f i = j
      · rw [switchSlots,dite_eq_left h,Function.comp_apply,h.choose_spec]
      rw [switchSlots,dite_eq_right h,switchSlots,dite_eq_right h])

theorem projected (f : I ↪ J) (F : (I → Ω) → ℝ) :
    (𝔼 b : J → Ω, F (b ∘ f)) = (𝔼 a, F a) := by
  have h := Fintype.expect_equiv (exchange f (Ω := Ω))
    (fun z => F (z.2 ∘ f)) (fun z => F z.1) (fun _ => rfl)
  rw [← univ_product_univ,expect_product,expect_product] at h
  simpa only [Fintype.expect_const] using h

theorem marginal (s : K) (f : I ↪ J) (F : X → (I → Ω) → ℝ) :
    (𝔼 b : (K → X) × (J → Ω), F (b.1 s) (b.2 ∘ f)) =
      𝔼 a, 𝔼 u, F a u := by
  rw [← univ_product_univ,expect_product,replace s]
  simp only [Function.update_self,projected,Fintype.expect_const]

end Erdos137.Relative.Joint.Noise
#print axioms Erdos137.Relative.Joint.Noise.marginal

import PriceTurnValue
import PriceCore
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open NumberField Finset Matrix Scalar Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {β γ : Type} [Fintype β] [Fintype γ] (e : Fin 4 × γ → β) (p : ℕ → ℕ)

def turnTable (m : ℕ) (g : γ → ℕ) : β → ℕ :=
  scatter e (fun x => if x.1.val < m then p x.1.val else if x.1.val = m then g x.2 else 0)

theorem turnTable_old (he : Function.Injective e) {m : ℕ} (g : γ → ℕ)
    (i : Fin 4) (τ : γ) (hi : i.val < m) :
    turnTable e p m g (e (i,τ)) = p i.val := by
  rw [turnTable,scatter_apply _ _ he,ite_eq_left hi]

theorem turnTable_new (he : Function.Injective e) (m : Fin 4) (g : γ → ℕ) (τ : γ) :
    turnTable e p m.val g (e (m,τ)) = g τ := by
  rw [turnTable,scatter_apply _ _ he]
  simp

theorem turnTable_cases {l : β} (m : Fin 4) (g : γ → ℕ)
    (h : turnTable e p m.val g l ≠ 0) :
    ∃ (i : Fin 4) (τ : γ), i.val ≤ m.val ∧ e (i,τ) = l := by
  unfold turnTable scatter at h
  split at h
  next he =>
    refine ⟨he.choose.1,he.choose.2,?_,he.choose_spec⟩
    dsimp at h
    split_ifs at h <;> first | omega | contradiction
  contradiction

theorem turnTable_prod {R : Type} [CommMonoid R]
    (he : Function.Injective e) (a : β → R) (b : ℕ → γ → R)
    (hab : ∀ i τ, a (e (i,τ)) = b i.val τ)
    (m : Fin 4) (g : γ → ℕ) :
    (∏ l, a l ^turnTable e p m.val g l) =
      (∏ τ, b m.val τ ^ g τ) * (∏ i : Fin m.val, ∏ τ, b i.val τ ^ p i.val) := by
  rw [← prod_subset (subset_univ (univ.image e)),prod_image he.injOn]
  · simp only [turnTable,scatter_apply _ _ he,Fintype.prod_prod_type,hab]
    have hh (i : Fin 4) (τ : γ) : b i.val τ ^ (if i.val < m.val then p i.val else
        if i.val = m.val then g τ else 0) =
        (if i = m then b m.val τ ^ g τ else 1) *
          (if i.val < m.val then b i.val τ ^ p i.val else 1) := by
      by_cases hi : i = m
      · subst i; simp
      simp [hi,show i.val ≠ m.val from fun h => hi (Fin.ext h)]
    simp only [hh,prod_mul_distrib,prod_ite_irrel,prod_const_one]
    rw [Fintype.prod_ite_eq' m (fun _ => ∏ τ, b m.val τ ^ g τ),
      Fin.prod_univ_eq_prod_range (fun i => if i < m.val then ∏ τ, b i τ ^ p i else 1),
      ← prod_filter,Fin.prod_univ_eq_prod_range (fun i => ∏ τ, b i τ ^ p i)]
    have h : (range 4).filter (· < m.val) = range m.val := by ext; simp;omega
    rw [h]
  intro l _ hl
  have h : ¬∃ x, e x = l := by simpa using hl
  rw [turnTable,scatter,dite_eq_right h,pow_zero]

end
end Erdos137.Price
#print axioms Erdos137.Price.turnTable_prod

import PriceSynchronized
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Real FlagOverlap Finset
open WindowPrice Profile
open Erdos364.Relative Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y}
  {J β : Type} [Fintype J] [Fintype β] {C : J → Cut} {x : J → Y → β → 𝓞 E}

def footing (hx : ∀ i, A.Typed (C i).I (x i)) (d₀ : J → ℝ) (H : ℝ) (s : ℕ) : Test E A :=
  (∑ i, stamp (hx i) (d₀ i) 0) + ∑ i, stamp (hx i) H s

theorem footing_seen (hx : ∀ i, A.Typed (C i).I (x i)) (d₀ : J → ℝ) (H : ℝ) (s : ℕ)
    {L : ScaledModel v κ} {W : World L.series} {y : W.Val (fun _ => Y)}
    (hy : W.Sees ((footing hx d₀ H s).read L) y) (i : J) (j : β) :
    W.HasTapMod (C i) (d₀ i) 0 (fun n w => x i (y n w) j) ∧
    W.HasTapMod (C i) H s (fun n w => x i (y n w) j) := by
  have ha := hy.assigns
  simp only [footing,Test.read_add,World.sees_sup,Test.read_sum,World.sees_finset_sup] at hy
  exact ⟨(stamp_iff _ ha _ _).mp (hy.1.2 i (mem_univ _)) j,
    (stamp_iff _ ha _ _).mp (hy.2.2 i (mem_univ _)) j⟩

variable {α γ : Type} [Fintype α] [Fintype γ] {m : α → ℕ} {k n : ℕ}
local notation "Γ" => γ ⊕ (Fin (n+1) ⊕ Whole m k)

theorem ground_of_footing {z : J → Y → Γ → 𝓞 E} (hz : ∀ i, A.Typed (C i).I (z i))
    (d₀ : J → ℝ) (H : ℝ) (s : ℕ) (L : ScaledModel v κ) (T : Test E A)
    (h : (footing hz d₀ H s).read L ≤ T.read L) : Ground v C z d₀ H s T L :=
  fun _ _ hy => footing_seen hz d₀ H s (hy.mono h)
end
end Erdos137.Price
#print axioms Erdos137.Price.ground_of_footing

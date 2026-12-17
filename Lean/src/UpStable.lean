import UpIntegral
import PriceActual

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Pair Erdos137.Shift.Band
open Erdos137.Price Finset NumberField
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {X Y : ℝ} {S T : Actual E}

def fixedRange (X : ℝ) (T : Actual E) := ∀ σ, compact X (T σ)

theorem fixedRange.direct (hs : fixedRange X S) (ht : fixedRange X T)
    (hx : 1 ≤ X) (hy : X ≤ Y) :
    galDirected 1 Y S T = galDirected 1 X S T := by
  have he (σ τ : Gal(E/ℚ)) (n : ℕ) := contact_stable hx hy
    (fun u hu h => (ht τ).1 u hu (Or.inr h.le)) (S σ).eval n
  have hz {n : ℕ} (hn : X < n) (σ τ : Gal(E/ℚ)) := contact_high hx
    (fun u hu h => (hs σ).1 u hu (Or.inl h)) (T τ).eval hn
  unfold galDirected galEdge localEdge nset
  simp only [he,div_one]
  symm
  refine sum_subset (Ioc_subset_Ioc (le_refl _) (Nat.floor_mono hy)) ?_
  intro n hn hn'
  have hp : X < n := lt_of_not_ge fun h => hn' (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,
    (Nat.le_floor_iff (zero_le_one.trans hx)).mpr h⟩)
  simp [oriented,hz hp]

theorem fixedRange.actual_eq {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
    (hs : fixedRange X S) (ht : fixedRange X T) (hx : 1 ≤ X) (hy : X ≤ Y) :
    actual hζ 1 Y S T = actual hζ 1 X S T := by
  have he (σ τ : Gal(E/ℚ)) := contact_stable hx hy
    (fun u hu h => (ht τ).1 u hu (Or.inr h.le)) (S σ).eval 1
  have hk (σ τ : Gal(E/ℚ)) := (hs σ).kernel_eq (ht τ) hy
  have h1 (U : Actual E) (hu : fixedRange X U) :
      galRank 1 Y U = galRank 1 X U :=
    sum_congr rfl fun σ _ => (hu σ).integral_eq hx hy (fun u => u^2)
  have h2 (U : Actual E) (hu : fixedRange X U) :
      galLog 1 Y U = galLog 1 X U :=
    sum_congr rfl fun σ _ => (hu σ).integral_eq hx hy (fun u => u)
  rw [actual,actual,hs.direct ht hx hy,ht.direct hs hx hy]
  simp only [meanArch,galArch,hk,galDiag,localDiag,he,galMoments,h1 S hs,h1 T ht,h2 S hs,h2 T ht]

variable {J : Type} {N : ℕ} (act : J → Gal(E/ℚ))

theorem single_fixed (s : J × Cell N) : fixedRange N (galSingle act s) :=
  fun σ => compact_fixed _

end
end Erdos137.Up
#print axioms Erdos137.Up.fixedRange.actual_eq

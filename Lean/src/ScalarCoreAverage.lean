import ScalarCoreReceipt
import GeomAverage

/- The same signed table for every infinite place. The normalization
here is the one used by Relative.frameOfRows. -/
namespace Erdos137.Scalar.Sink.Cyclotomic
open Erdos137.Relative NumberField Finset Module
open scoped Classical
noncomputable section
variable {E F I : Type} [Field E] [NumberField E] {X : ℕ}
  [Field F] [NumberField F] [Algebra F E] [IsGalois F E] [IsTotallyReal F]
  (C : Family Gal(E/F) E I X)

def average (p : C.Table) :=
  (∑ v : InfinitePlace E, (v.mult:ℝ) *
    (Core.graph (partner F v.embedding) X).evaluate (C.joined p)) / finrank ℚ E

theorem average_le [IsTotallyComplex E] (hF : finrank ℚ F = 2)
    (hx : 9 ≤ X) (r w : ℕ) (hr : 0 < r)
    (hs : ∀ φ : E →+* ℂ, C.Compatible (partner F φ)) :
    let n := 2*(r*w)
    let d := (finrank F E:ℝ)
    average C (C.values r w) ≤
      2*d*(n+1)*n^2*(Trace.profile X).A + index n/2*edgeVolume F E +
        Core.mesh r*(2*d)*index n := by
  intro n d
  rw [edge_volume hF,Mixed.archIntegral_eq]
  let b := 2*d*(n+1)*n^2*(Trace.profile X).A + index n/2*(d*Mixed.archCost) +
        Core.mesh r*(2*d)*index n
  have he (v : InfinitePlace E) :
      (Core.graph (partner F v.embedding) X).evaluate (C.joined (C.values r w)) ≤ b := by
    have h := C.core_budget r w hx hr _ (hs v.embedding)
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank] at h
    exact h
  change average C (C.values r w) ≤ b
  rw [average,div_le_iff₀ (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E)) :
    0 < (finrank ℚ E:ℝ))]
  refine (sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (he v) (Nat.cast_nonneg v.mult))).trans_eq ?_
  rw [← sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq,mul_comm]

variable {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
  (hm : M.Prime) (hx : (X:ℝ) < M-1) [IsGalois ℚ E] [IsTotallyComplex E]
  (hF : finrank ℚ F = 2) (Y : ℝ) (A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E)
  (hd : ∀ j, (A j).det ≠ 0)

theorem exchange_budget (hX : 9 ≤ X) (ho : M%2=1) (r w Z : ℕ)
    (hr : 0 < r) (hz : 32*(r*w) ≤ Z) :
    let C := family hζ hm hx hF Y A hd
    let n := 2*(r*w)
    let d := (finrank F E:ℝ)
    ∃ p, C.Receipts r w Z p ∧
      average C p ≤ 2*d*(n+1)*n^2*(Trace.profile X).A + index n/2*edgeVolume F E +
        Core.mesh r*(2*d)*index n := by
  intro C n d
  exact ⟨C.values r w,C.receipts r w Z hz,
    average_le C hF hX r w hr (compatible hζ hm hx hF Y A hd ho)⟩

end
end Erdos137.Scalar.Sink.Cyclotomic

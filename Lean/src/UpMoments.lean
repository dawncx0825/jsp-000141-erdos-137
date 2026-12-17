import UpBandOrders
import UpSheet
import TraceProfile

namespace Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative Erdos137.Shift.Band Erdos137.Price
open NumberField Finset Module Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  (w k : ℕ) (hw : 2*Z ≤ k*w) (t : ℝ) (ht : (X:ℝ) ≤ t)

set_option maxHeartbeats 1600000

variable {G : Type} [Fintype G]

theorem band_first (hX : 9 ≤ X) (n : ℕ) :
    (∑ s : BandSlot G X, bandMass s * bandEval id n s) =
      2*(Fintype.card G:ℝ)*(n+1)*n*(Trace.profile X).R := by
  have H (s : BandSlot G X) :
      bandMass s * bandEval id n s = ((n:ℝ)+1)*n*(bandMass s*bandTrace s) := by
    simp only [bandEval,id_eq,order_sum]
    ring
  simp_rw [H]
  rw [← mul_sum,band_trace (G:=G) (by omega : 1 ≤ X) (fun x => x),
    (Trace.profile_fits X).1]
  ring

theorem band_second (hX : 9 ≤ X) (n : ℕ) :
    (∑ s : BandSlot G X, bandMass s * bandEval (fun x => x^2) n s) =
      2*(Fintype.card G:ℝ)*(n+1)*n^2*(Trace.profile X).Q +
       (Fintype.card G:ℝ)*index n*(∫ t : ℝ, Mixed.profile t ^ 2)/2 := by
  have H (s : BandSlot G X) :
      bandMass s * bandEval (fun x => x^2) n s =
        ((n:ℝ)+1)*n^2*(bandMass s*(bandTrace s)^2) + index n/2*(bandMass s*(bandOrder s)^2) := by
    simp only [bandEval,order_sq]
    ring
  simp_rw [H]
  rw [sum_add_distrib,← mul_sum,← mul_sum,band_trace (G:=G) (by omega : 1 ≤ X) (fun x => x^2),
    (Trace.profile_fits X).2,band_square hX]
  ring

include d hw ht in
theorem sheet_moments (hX : 9 ≤ X) (m : ℕ) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let S := sheet hζ hm hf C (fun i => i.val) act Q r n w k t m
    let e := (finrank F E:ℝ)
    S.ranks = 2*e*(n+1)*n*(Trace.profile X).R + ∑ j, (S.f j).R ∧
    (∑ i, (S.p i).Q) = (2*e*(n+1)*n^2*(Trace.profile X).Q +
       e*index n*(∫ t : ℝ, Mixed.profile t ^ 2)/2) + ∑ j, (S.f j).Q := by
  intro C act n S e
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hr := (sum_orders d w k hw t ht hx id rfl _ (reads_rank (hx.trans ht))).trans
    (band_first (G:=Gal(E/F)) hX n)
  have hs := (sum_orders d w k hw t ht hx (fun x => x^2) (by norm_num) _
    (reads_square (hx.trans ht))).trans (band_second (G:=Gal(E/F)) hX n)
  have hh : Fintype.card Gal(E/F) = finrank F E := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  rw [hh] at hr hs
  exact ⟨sub_eq_iff_eq_add.mp hr,sub_eq_iff_eq_add.mp hs⟩

end
end Erdos137.Up
#print axioms Erdos137.Up.sheet_moments

import GeomBands
import ScalarAssembly

namespace Erdos137.Relative
open Erdos137.Scalar Finset Real
open scoped Classical
noncomputable section

def TraceFits (X : ℕ) (T : Profile) : Prop :=
  T.R = (∫ u in (1:ℝ)..(X:ℝ), (Trace.carry u:ℝ)/u^2) ∧
  T.Q = (∫ u in (1:ℝ)..(X:ℝ), (Trace.carry u:ℝ)^2/u^2)

variable {G : Type} [Fintype G] {X : ℕ} {T : Profile}

/-- The two copies correspond to the two base embeddings, with the
positive-order family only on the selected one. -/
abbrev BandSlot (G : Type) (X : ℕ) := G × Bool × Cell X

def bandMass (s : BandSlot G X) := cellMass s.2.2
def bandTrace (s : BandSlot G X) := cellT s.2.2
def bandOrder (s : BandSlot G X) := if s.2.1 then cellA s.2.2 else 0

omit [Fintype G] in
theorem band_nonneg (s : BandSlot G X) : 0 ≤ bandMass s :=
  cell_width_nonneg (mem_Ico.mp s.2.2.1.property).1 _

omit [Fintype G] in
theorem band_admissible (s : BandSlot G X) :
    ∃ t a : ℕ, bandTrace s = t ∧ bandOrder s = a ∧ a ≤ 2*t := by
  refine ⟨s.2.2.1.val%9,?_⟩
  unfold bandOrder
  split
  · exact ⟨cellOrder s.2.2.1.val s.2.2.2,rfl,rfl,cell_order_le (mem_Ico.mp s.2.2.1.property).1 s.2.2.2⟩
  · exact ⟨0,rfl,(Nat.cast_zero (R:=ℝ)).symm,Nat.zero_le _⟩

theorem band_trace (hX : 1 ≤ X) (f : ℝ → ℝ) :
    (∑ s : BandSlot G X, bandMass s * f (bandTrace s)) =
      2*(Fintype.card G:ℝ)*(∫ u in (1:ℝ)..(X:ℝ), f (Trace.carry u)/u^2) := by
  rw [← cell_trace hX f]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,bandMass,bandTrace,sum_const,
    card_univ,nsmul_eq_mul,Fintype.card_bool,Nat.cast_ofNat]
  ring

theorem band_order (hX : 9 ≤ X) (f : G → ℝ → ℝ) (hf : ∀ g, f g 0 = 0) :
    (∑ s : BandSlot G X, bandMass s * f s.1 (bandOrder s)) =
      ∑ g : G, ((3/10-3/25)*f g 1 + (1-3/10)*f g 2) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [bandMass,bandOrder,Bool.false_eq_true,ite_false,ite_true,hf,mul_zero,
    sum_const_zero,add_zero]
  exact cell_order hX (f g) (hf g)

theorem band_square (hX : 9 ≤ X) :
    (∑ s : BandSlot G X, bandMass s * (bandOrder s)^2) =
      (Fintype.card G:ℝ)*(∫ t : ℝ, Mixed.profile t ^ 2) := by
  have h := band_order (G:=G) hX (fun _ a => a^2) (by simp)
  rw [h,sum_const,card_univ,nsmul_eq_mul,Mixed.orderSquare_eq,Mixed.orderSquare]
  ring

theorem band_height (hX : 9 ≤ X) (H U : G → ℝ) :
    (∑ s : BandSlot G X, bandMass s * (bandOrder s * (H s.1 + U s.1))) =
      (∑ g, (79/50)*U g) + ∑ g, (79/50)*H g := by
  rw [band_order hX (fun g a => a * (H g + U g)) (by simp),← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem band_leading (hX : 9 ≤ X) (hT : TraceFits X T) (m : ℕ) (H U : G → ℝ) :
    (∑ s : BandSlot G X, bandMass s*(∑ i ∈ range (m+1),
      order m (bandTrace s) (bandOrder s) i*gs m (H s.1+U s.1) i)) -
      2*(Fintype.card G:ℝ)*(m*T.R)*gram m =
      index m*((∑ g, (79/50)*U g) + ∑ g, (79/50)*H g) := by
  refine packet_leading m _ _ _ T bandMass bandTrace bandOrder (fun s => H s.1+U s.1)
    ?_ (band_height hX H U)
  rw [hT.1]
  exact band_trace (by omega : 1 ≤ X) id

theorem band_packet_square {I J : Type} [Fintype I] [Fintype J]
    (hX : 9 ≤ X) (hT : TraceFits X T) (m : ℕ)
    (p : I → Profile) (f : J → Profile) (q : BandSlot G X → I → ℝ) (r : BandSlot G X → J → ℝ)
    (hp : ∀ i, (p i).Q = ∑ s, bandMass s*(q s i)^2)
    (hf : ∀ i, (f i).Q = ∑ s, bandMass s*(r s i)^2)
    (hm : ∀ s, univ.val.map (q s) = univ.val.map (fun i : Fin (m+1) =>
      order m (bandTrace s) (bandOrder s) i.val) + univ.val.map (r s)) :
    (∑ i, (p i).Q) =
      (2*(Fintype.card G:ℝ)*(m+1)*m^2*T.Q+
       (Fintype.card G:ℝ)*index m*(∫ t : ℝ, Mixed.profile t ^ 2)/2) + ∑ j, (f j).Q := by
  refine packet_square m _ _ T p f bandMass bandTrace bandOrder q r hp hf ?_ (band_square hX) hm
  rw [hT.2]
  exact band_trace (by omega : 1 ≤ X) (fun a => a^2)

end
end Erdos137.Relative
#print axioms Erdos137.Relative.band_leading
#print axioms Erdos137.Relative.band_packet_square

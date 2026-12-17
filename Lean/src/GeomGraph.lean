import GeomConcrete

namespace Erdos137.Relative
open Erdos137.Scalar Finset Real Filter Topology
open scoped Classical BigOperators
noncomputable section

variable {I J G : Type} [Fintype I] [Fintype J] [Fintype G]
    {X : ℕ} {T : Profile}

/-- The coefficient of a uniform metric shift is the total packet rank.
Zero-order rows can be included on both sides. -/
theorem band_packet_rank (hX : 9 ≤ X) (hT : TraceFits X T) (m : ℕ)
    (p : I → Profile) (f : J → Profile) (q : BandSlot G X → I → ℝ) (r : BandSlot G X → J → ℝ)
    (hp : ∀ i, (p i).R = ∑ s, bandMass s*q s i)
    (hf : ∀ i, (f i).R = ∑ s, bandMass s*r s i)
    (hm : ∀ s, univ.val.map (q s) = univ.val.map (fun i : Fin (m+1) =>
      order m (bandTrace s) (bandOrder s) i.val) + univ.val.map (r s)) :
    (∑ i, (p i).R) =
      2*(Fintype.card G:ℝ)*(m+1)*m*T.R + ∑ j, (f j).R := by
  have he (s : BandSlot G X) :
      (∑ i, bandMass s*q s i) =
        ((m:ℝ)+1)*m*(bandMass s*bandTrace s) + ∑ i, bandMass s*r s i := by
    have h := moments_of_orders _ _ _ (hm s) (fun x => x)
    rw [Fin.sum_univ_eq_sum_range (fun i => order m (bandTrace s) (bandOrder s) i),order_sum] at h
    rw [← mul_sum,← mul_sum,h]
    ring
  have ht : (∑ s : BandSlot G X, bandMass s * bandTrace s) = 2*(Fintype.card G:ℝ)*T.R := by
    rw [hT.1]
    exact band_trace (by omega : 1 ≤ X) id
  simp_rw [hp,hf]
  rw [sum_comm]
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,ht,sum_comm (s:=univ) (t:=univ)]
  ring

/-- S §8.3–5, at a fixed graph metric. L indexes the finite calibration
average. oldCost is the common contribution from the old markers,
excluding the term arising from log P. No assertion of existence of
these numerical bounds is made here. -/
def GraphTests (volume flags det blocks leaf contact rank : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (k : ℕ) (loss shift fee : Fin (k+1) → ℝ)
    (width avgLogP oldCost : ℝ),
    (∀ l, loss l ≤ shift l + fee l) ∧
    (𝔼 l, shift l) ≤ -(width-avgLogP)*rank + blocks + η ∧
    (𝔼 l, fee l) ≤ width*rank + leaf + oldCost + η ∧
    oldCost + avgLogP*rank + volume - flags - det - contact - η ≤ (𝔼 l, loss l)

theorem graph_rr {volume flags det blocks leaf contact rank : ℝ}
    (h : GraphTests volume flags det blocks leaf contact rank) :
    volume ≤ blocks + flags + leaf + contact + det := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k,loss,shift,fee,w,P,old,hN,hD,hF,hL⟩ := h (ε/3) (by positivity)
  have ha : (𝔼 l, loss l) ≤ 𝔼 l, (shift l + fee l) :=
    expect_le_expect fun l _ => hN l
  rw [expect_add_distrib] at ha
  linarith only [ha,hD,hF,hL]

/-- Data at a fixed scale in S §8.6. Each coefficient is the
archimedean average of the log norm of a scalar multiplying a packet. -/
structure GraphScale (I J : Type) where
  H : ℝ
  G : ℝ
  scalarG : J → ℝ
  flags : ℝ
  coeff : I → ℝ

def graphBlocks (m : ℕ) (e : ℝ) (T : Profile) (f : J → Profile) (a : GraphScale I J) :=
  m*T.R*(e*(m+1)*m*T.B-e*a.G) +
    ∑ j, ((f j).B*(f j).R/e-(f j).R*a.scalarG j)

def graphDet (D : ℝ) (p : I → Profile) (a : GraphScale I J) :=
  D - ∑ i, (p i).R*a.coeff i

def graphRenormalize (m : ℕ) (a : GraphScale I J) : GraphScale I J where
  H := 0
  G := a.G + (m+1)*a.H
  scalarG j := a.scalarG j + a.H
  flags := a.flags
  coeff i := a.coeff i - a.H

theorem graph_cancel (m : ℕ) (e D : ℝ) (T : Profile) (p : I → Profile) (f : J → Profile)
    (a : GraphScale I J)
    (hr : (∑ i, (p i).R) = e*(m+1)*m*T.R + ∑ j, (f j).R) :
    graphBlocks m e T f a + graphDet D p a =
      graphBlocks m e T f (graphRenormalize m a) + graphDet D p (graphRenormalize m a) := by
  simp only [graphBlocks,graphDet,graphRenormalize,mul_add,mul_sub,sum_sub_distrib,
    sum_add_distrib,← sum_mul,hr]
  ring

end
end Erdos137.Relative
#print axioms Erdos137.Relative.band_packet_rank
#print axioms Erdos137.Relative.graph_rr
#print axioms Erdos137.Relative.graph_cancel

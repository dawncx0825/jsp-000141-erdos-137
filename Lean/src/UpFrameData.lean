import GeomConcrete
import UpMoments

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Scalar NumberField Module Finset Real
open scoped Classical
noncomputable section

def volumeTarget (X n : ℕ) (d V C D U : ℝ) :=
  let T := Trace.profile X
  let δ := (D-log 12/2)/2*orderMass
  index n*(d*(V+δ)-d*(C+δ)/2) + (n+1)*(2*d*(n^2*T.C+D/2*(n^2*T.Q))) +
    index n*d*((79/50)*U)

variable {G I : Type} [Fintype G] [Fintype I] {X n : ℕ}

theorem frame_data (hX : 9 ≤ X) (d V C D U F Edge ε frame : ℝ)
    (H : G → ℝ) (S : Sheet I) (hc : (Fintype.card G : ℝ) = d)
    (hs : let T := Trace.profile X
          (∑ i, (S.p i).Q) = (2*d*(n+1)*n^2*T.Q + d*index n*orderMass/2) + ∑ i, (S.f i).Q)
    (he : let T := Trace.profile X
          errors (2*d) D S.p S.f S.leaf (2*d*(n+1)*n^2*T.A+index n/2*Edge)
            frame (leadingRows X n H (fun _ => U)) ≤ ε*(2*d)*index n)
    (ht : let T := Trace.profile X
          volumeTarget X n d V C D U + (∑ j, (S.f j).C) ≤
            n*T.R*(2*d*(n+1)*n*T.B-2*d*gram n) +
            (∑ j, (S.f j).B*(S.f j).R/(2*d)) + 2*d*(index n*F) +
              (∑ i, (S.p i).bill (2*d) (S.leaf i)) + frame) :
    Nonempty (FrameData n d V C F orderMass (markedSum H) Edge ε (Trace.profile X)) := by
  have h := band_leading hX (Trace.profile_fits X) n H (fun _ => U)
  rw [sum_const,card_univ,nsmul_eq_mul,hc] at h
  refine ⟨{
    I := I
    H := I
    p := S.p
    f := S.f
    leaf := S.leaf
    Dabs := D
    U := d*((79/50)*U)
    G := gram n
    frame := frame
    leading := leadingRows X n H (fun _ => U)
    vol := volumeTarget X n d V C D U
    squares := hs
    volume := ?_
    lead := h.le
    error := he
    comparison := ht }⟩
  dsimp only [volumeTarget]
  exact le_of_eq (by ring)

end
end Erdos137.Up
#print axioms Erdos137.Up.frame_data

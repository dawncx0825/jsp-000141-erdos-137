import GeomMoments
import GeomEnlarge

namespace Erdos137.Relative
open Erdos137.Scalar NumberField Finset Real
open scoped Classical
noncomputable section

variable {G : Type} [Fintype G] {X : ℕ} {T : Profile}

def leadingRows (X m : ℕ) (H U : G → ℝ) :=
  ∑ s : BandSlot G X, bandMass s*(∑ i ∈ range (m+1),
    order m (bandTrace s) (bandOrder s) i*gs m (H s.1+U s.1) i)

def markedSum (H : G → ℝ) := ∑ g, (79/50)*H g

def orderMass := ∫ t : ℝ, Mixed.profile t ^ 2

/-- Construct the five finite estimates from individual local bounds,
a multiset identity for the row orders, and two global inequalities.
No moment or leading-height estimate is assumed. -/
theorem frameOfRows {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (hX : 9 ≤ X) (hT : TraceFits X T) (m : ℕ)
    (Dabs V C M Edge ε frame : ℝ) (H U : G → ℝ)
    (p : I → Profile) (f : J → Profile) (leaf : I → ℝ)
    (q : BandSlot G X → I → ℝ) (r : BandSlot G X → J → ℝ)
    (μ vol pivot cut mean : S → ℝ)
    (hp : ∀ i, (p i).Q = ∑ s, bandMass s*(q s i)^2)
    (hf : ∀ i, (f i).Q = ∑ s, bandMass s*(r s i)^2)
    (hm : ∀ s, univ.val.map (q s) = univ.val.map (fun i : Fin (m+1) =>
      order m (bandTrace s) (bandOrder s) i.val) + univ.val.map (r s))
    (hμ : ∀ s, 0 ≤ μ s)
    (hv : ∀ s, index m*(pivot s-cut s/2)+(m+1)*mean s ≤ vol s) :
    let d := (Fintype.card G : ℝ)
    let δ := (Dabs-log 12/2)/2*orderMass
    d*(V+δ)+markedSum U ≤ (∑ s, μ s*pivot s) →
    (∑ s, μ s*cut s) ≤ d*(C+δ) →
    2*d*(m^2*T.C+Dabs/2*(m^2*T.Q)) ≤ (∑ s, μ s*mean s) →
    errors (2*d) Dabs p f leaf
      (2*d*(m+1)*m^2*T.A+index m/2*Edge) frame (leadingRows X m H U) ≤
        ε*(2*d)*index m →
    (∑ s, μ s*vol s) + (∑ j, (f j).C) ≤
      m*T.R*(2*d*(m+1)*m*T.B - 2*d*gram m) +
      (∑ j, (f j).B*(f j).R/(2*d)) + 2*d*(index m*M) +
        (∑ i, (p i).bill (2*d) (leaf i)) + frame →
    Nonempty (FrameData m d V C M orderMass (markedSum H) Edge ε T) := by
  intro d δ hP hC hM herr hframe
  exact ⟨{
    I := I
    H := J
    p := p
    f := f
    leaf := leaf
    Dabs := Dabs
    U := markedSum U
    G := gram m
    frame := frame
    leading := leadingRows X m H U
    vol := ∑ s, μ s*vol s
    squares := band_packet_square hX hT m p f q r hp hf hm
    volume := packet_volume m d Dabs (log 12/2) V C (markedSum U) orderMass
      T μ vol pivot cut mean hμ hv hP hC hM
    lead := (band_leading hX hT m H U).le
    error := herr
    comparison := hframe }⟩

theorem sum_flag_monomials (E : Type) [Field E] [NumberField E] (n m : ℕ) :
    (∑ v ∈ represented E n, measure v*(∑ i ∈ range (m+1),
      scaleW n (place v).resPrime*centered m i*gs m (log 2/2) i)) =
      index m * chargeSum E n := by
  unfold chargeSum chargeAt
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [flag_weighted]
  ring

end
end Erdos137.Relative
#print axioms Erdos137.Relative.frameOfRows
#print axioms Erdos137.Relative.sum_flag_monomials

import ScalarTransfer

/- Finite comparison algebra of S §§8.1, 9.1, 10.3. Discounted volumes,
differents and heights are already averaged over the relevant places.
The weighted-frame comparison itself is an explicit hypothesis. -/
namespace Erdos137.Scalar
open Finset Real
noncomputable section

/-- A, B, R, squared-order mass and scalar contact of one slot profile. -/
structure Profile where
  A : ℝ
  B : ℝ
  R : ℝ
  Q : ℝ
  C : ℝ

namespace Profile

def energy (e D : ℝ) (f : Profile) := f.A + D/2*f.Q + f.B*f.R/e - f.C

def bill (e : ℝ) (f : Profile) (leaf : ℝ) := f.C-f.B*f.R/e+leaf

theorem bill_eq (e D : ℝ) (f : Profile) (leaf : ℝ) :
    bill e f leaf = f.A+D/2*f.Q+(leaf-energy e D f) := by
  unfold bill energy
  ring

end Profile

variable {I H : Type*} [Fintype I] [Fintype H]

/-- The four contributions from the packet presentation in S §9.1, with leaf energy
summed per packet. The two last inputs are the log determinant integral
plus the frame charge, and the integrated volume of the leading rows. -/
def errors (e D : ℝ) (p : I → Profile) (f : H → Profile) (leaf : I → ℝ)
    (target frame leading : ℝ) :=
  (∑ i, (leaf i-(p i).energy e D)) +
    (∑ j, (f j).energy e D) +
    ((∑ i, (p i).A)-(∑ j, (f j).A)-target) +
    (frame-leading)

/-- The scalar rows contribute their energy to the residue. -/
theorem ledger (e D : ℝ) (p : I → Profile) (f : H → Profile) (leaf : I → ℝ)
    (target frame leading Q : ℝ)
    (hQ : (∑ i, (p i).Q) = Q + ∑ j, (f j).Q) :
    (∑ j, (f j).B*(f j).R/e) + (∑ i, (p i).bill e (leaf i)) +
      frame - (∑ j, (f j).C) =
      target+leading+D/2*Q+errors e D p f leaf target frame leading := by
  simp_rw [fun i => Profile.bill_eq e D (p i) (leaf i)]
  unfold errors Profile.energy
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hQ]
  ring

/-- The single symmetric block remaining after the scalar blocks have
been subtracted. No sign or separate smallness is imposed on the four
errors, only a common upper bound. -/
theorem remove_scalar (e D : ℝ) (p : I → Profile) (f : H → Profile) (leaf : I → ℝ)
    (target frame leading Q V Δ B G S slack : ℝ)
    (hQ : (∑ i, (p i).Q) = Q + ∑ j, (f j).Q)
    (herr : errors e D p f leaf target frame leading ≤ slack)
    (hframe : V + (∑ j, (f j).C) ≤
      Δ*(B-e*G) + (∑ j, (f j).B*(f j).R/e) + e*S +
        (∑ i, (p i).bill e (leaf i)) + frame) :
    V - D/2*Q ≤ e*S + (leading-e*Δ*G) + Δ*B + target + slack := by
  have he := ledger e D p f leaf target frame leading Q hQ
  linarith only [he,hframe,herr]

/-- Final finite-degree transfer with one of the two base embeddings
selected. Here R₂ is the integral of the squared order, P the weighted sum of mark
heights, Edge the archimedean sum including the positive reflection,
T the trace profile, U the representative correction, E the absolute
log root discriminant of the enlargement and D the base different. -/
theorem frame_step (n : ℕ) (d E D V C S R₂ P Edge U ε : ℝ) (T : Profile)
    (p : I → Profile) (f : H → Profile) (leaf : I → ℝ)
    (frame leading G vol : ℝ)
    (hQ : (∑ i, (p i).Q) =
      (2*d*(n+1)*n^2*T.Q+d*index n*R₂/2) + ∑ j, (f j).Q)
    (hvol :
      let δ := (E-D)/2*R₂
      index n*(d*(V+δ)+U-d*(C+δ)/2)+(n+1)*(2*d*(n^2*T.C+E/2*(n^2*T.Q))) ≤ vol)
    (hlead : leading - 2*d*(n*T.R)*G ≤ index n*(U + P))
    (herr : errors (2*d) E p f leaf
        (2*d*(n+1)*n^2*T.A+index n/2*Edge) frame leading ≤ ε*(2*d)*index n)
    (hframe : vol + (∑ j, (f j).C) ≤
      n*T.R*(2*d*(n+1)*n*T.B - 2*d*G) +
      (∑ j, (f j).B*(f j).R/(2*d)) + 2*d*(index n*S) +
        (∑ i, (p i).bill (2*d) (leaf i)) + frame) :
    d*index n*(V-C/2-D/4*R₂-2*S) ≤ index n*P+index n/2*Edge+
      2*d*(n+1)*n^2*T.energy 1 0 + ε*(2*d)*index n := by
  have he := remove_scalar (2*d) E p f leaf _ frame leading _ vol (n*T.R)
    (2*d*(n+1)*n*T.B) G (index n*S) _ hQ herr hframe
  have hv := volume_transfer n d V C U (n^2*T.C) E D R₂ T.Q
  dsimp only at hvol hv
  unfold Profile.energy
  linear_combination he + hvol + hlead - hv

/-- Final finite-degree transfer with one of the two base embeddings
selected. Here R₂ is the integral of the squared order, H₀ the mark
height, A the archimedean form including the positive reflection,
T the trace profile, U the representative correction, E the absolute
log root discriminant of the enlargement and D the base different. -/
theorem filtered_step (n : ℕ) (d E D V C S R R₂ H₀ A U ε : ℝ) (T : Profile)
    (p : I → Profile) (f : H → Profile) (leaf : I → ℝ)
    (frame leading G vol : ℝ)
    (hQ : (∑ i, (p i).Q) =
      (2*d*(n+1)*n^2*T.Q+d*index n*R₂/2) + ∑ j, (f j).Q)
    (hvol :
      let δ := (E-D)/2*R₂
      index n*(d*(V+δ)+U-d*(C+δ)/2)+(n+1)*(2*d*(n^2*T.C+E/2*(n^2*T.Q))) ≤ vol)
    (hlead : leading - 2*d*(n*T.R)*G ≤ index n*(U + d*R*H₀))
    (herr : errors (2*d) E p f leaf
        (2*d*(n+1)*n^2*T.A+index n/2*d*A) frame leading ≤ ε*(2*d)*index n)
    (hframe : vol + (∑ j, (f j).C) ≤
      n*T.R*(2*d*(n+1)*n*T.B - 2*d*G) +
      (∑ j, (f j).B*(f j).R/(2*d)) + 2*d*(index n*S) +
        (∑ i, (p i).bill (2*d) (leaf i)) + frame) :
    d*index n*(V-C/2-D/4*R₂-2*S) ≤ index n*d*R*H₀+index n/2*d*A+
      2*d*(n+1)*n^2*T.energy 1 0 + ε*(2*d)*index n := by
  have h := frame_step n d E D V C S R₂ (d*R*H₀) (d*A) U ε T p f leaf frame
    leading G vol hQ hvol hlead (by rw [← mul_assoc (index n/2) d A]; exact herr) hframe
  simpa only [mul_assoc] using h

end
end Erdos137.Scalar

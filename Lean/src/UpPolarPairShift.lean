import UpPolarReflected
namespace Erdos137.Calibration
open Finset
open scoped Classical BigOperators
noncomputable section
variable {σ L : Type} [Fintype σ] [Nonempty σ] [Fintype L] [Nonempty L]
    {n : ℕ} {H ε : ℝ}


theorem paired_shift (D X Z : σ → ℝ) {H u B v Y ε : ℝ}
    (hd : ∀ s, |D s - X s - (H/2)*Z s| ≤ ε/2)
    (hv : |v - Y - (H/2+u)*B| ≤ ε/2) :
    (𝔼 s, (H*B + H*Z s))/2 + u*B - ε ≤ v + (𝔼 s, D s) - (𝔼 s, (X s+Y)) := by
  have hm := le_expect (s:=univ) univ_nonempty fun i _ => (abs_le.mp (hd i)).1
  simp only [expect_add_distrib,expect_sub_distrib,expect_const univ_nonempty,← mul_expect] at hm ⊢
  linarith only [hm,(abs_le.mp hv).1]

def combine_reflection (g J : σ → L → Fin n → ℝ) (Q : σ → Fin n → ℝ)
    (x d R : σ → L → ℝ) (Y v B : L → ℝ) (Y' : L → ℝ) (u overhead : ℝ)
    (hcost : overhead ≤ ε)
    (hs : ∀ l, v l - (u*B l - (𝔼 s, extraBill H (innerPoint n H) (J s l) (Q s))/2 + overhead) ≤
      (𝔼 s, (x s l + Y' l))/2 + (𝔼 s, R s l)/2 - (𝔼 s, d s l))
    (X : σ → L → ℝ)
    (hd : ∀ s l, |d s l - X s l - (H/2)*(∑ i, (g s l i-J s l i))| ≤ ε/2)
    (hv : ∀ l, |v l - Y l - (H/2+u)*B l| ≤ ε/2)
    (hy : ∀ l, |Y' l - Y l - H*B l| ≤ ε)
    (hr : ∀ s, (𝔼 l, (R s l - (X s l + Y l) -
        rearBill H (innerPoint n H) (g s l) (Q s))) ≤ ε) :
    Reflected g J (fun s l => x s l - X s l) H ε where
  F := fun s l => x s l + Y' l
  R := R
  S := fun s l => X s l + Y l
  D := d
  Q := Q
  B := B
  u := u
  Y := fun l => H*B l
  v := v
  overhead := overhead
  small := hcost
  sweep := hs
  shift := fun l => paired_shift (fun s => d s l) (fun s => X s l)
    (fun s => ∑ i, (g s l i-J s l i)) (fun s => hd s l) (hv l)
  front := by
    intro s
    refine expect_le univ_nonempty fun l _ => ?_
    linarith only [(abs_le.mp (hy l)).2]
  rear := hr

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.combine_reflection

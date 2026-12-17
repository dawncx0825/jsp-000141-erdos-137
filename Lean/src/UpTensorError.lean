import UpTensorSweep
namespace Erdos137.Calibration
open Real Finset
open scoped Classical BigOperators
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A]

variable (D : ℝ) (h : I → A → ℝ) {H n : ℝ}
theorem centered_bound (hh : ∀ i j, h i j ∈ Set.Icc 0 H) (x : I → A) :
    |depth D h x - (D+mean h)| ≤ Fintype.card I * H := by
  have h₁ : (∑ i, h i (x i)) ∈ Set.Icc 0 (Fintype.card I * H) :=
    ⟨sum_nonneg fun i _ => (hh i _).1,by
      simpa using sum_le_sum (s:=univ) (fun i _ => (hh i (x i)).2)⟩
  have h₂ : mean h ∈ Set.Icc 0 (Fintype.card I * H) :=
    ⟨sum_nonneg fun i _ => expect_nonneg fun j _ => (hh i j).1,by
      simpa [mean] using sum_le_sum (s:=univ) (fun i _ =>
        expect_le univ_nonempty (fun j _ => (hh i j).2))⟩
  unfold depth
  exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩

variable (p : (I → A) → ℝ) (f : ((I → A) → ℝ) → ℝ)
    {R M ε δ : ℝ}

def remainder (H n M R ε δ : ℝ) :=
  δ + ε + 2*(2*H*n^3)*R + (M*R+M*M)*(2*exp (-(n^2)))

theorem variation (hh : ∀ i j, h i j ∈ Set.Icc 0 H) (hH : 0 < H) (hn : 1 ≤ n)
    (hs : (Fintype.card I:ℝ) ≤ n^4) (hM : Fintype.card I * H ≤ M)
    (hB : 2*H*n^3 ≤ M) (hr : 0 ≤ R) (hp : ∀ j, |p j| ≤ M)
    (hm : Monotone f) :
    let d := depth D h
    let l := D + mean h - 2*H*n^3
    let u := D + mean h + 2*H*n^3
    sweep p f R ε (fun _ => l) (fun j => max (d j) l) →
    sweep p f R ε (fun j => min (d j) u) (fun _ => u) →
    discrepancy p f (fun _ => l) ≤ δ →
    -δ ≤ discrepancy p f (fun _ => u) →
    |discrepancy p f d| ≤ remainder H n M R ε δ := by
  intro d l u
  exact crop d p f (D+mean h) (2*H*n^3) M R (by positivity) hB hr
    (fun j => (centered_bound D h hh j).trans hM) hp (concentration D h hH hh hn hs)
    (hm (fun j => le_max_left _ _)) (hm (fun j => min_le_left _ _))

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.variation

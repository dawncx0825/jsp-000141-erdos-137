import UpTensorChoose
import UpTensorVarying
namespace Erdos137.Calibration.Varying
open Real Finset
open scoped Classical BigOperators
noncomputable section
variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

variable (D : ℝ) (h : ∀ i, A i → ℝ) {H n : ℝ}
theorem centered_bound (hh : ∀ i j, h i j ∈ Set.Icc 0 H) (x : (∀ i, A i)) :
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

variable (p : ((∀ i, A i)) → ℝ) (f : (((∀ i, A i)) → ℝ) → ℝ)
    {R M ε δ : ℝ}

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

structure Bounds (D : ℝ) (h : ∀ i, A i → ℝ) (p : ((∀ i, A i)) → ℝ)
    (f : (((∀ i, A i)) → ℝ) → ℝ) (H n M R ε δ : ℝ) : Prop where
  steps : ∀ i j, h i j ∈ Set.Icc 0 H
  fees : ∀ j, |p j| ≤ M
  mono : Monotone f
  lower : let l := D + mean h - 2*H*n^3
          sweep p f R ε (fun _ => l) (fun j => max (depth D h j) l) ∧
          discrepancy p f (fun _ => l) ≤ δ
  upper : let u := D + mean h + 2*H*n^3
          sweep p f R ε (fun j => min (depth D h j) u) (fun _ => u) ∧
          -δ ≤ discrepancy p f (fun _ => u)



theorem Bounds.apply {D : ℝ} {h : ∀ i, A i → ℝ} {p : ((∀ i, A i)) → ℝ}
    {f : (((∀ i, A i)) → ℝ) → ℝ} (B : Bounds D h p f H n M R ε δ)
    (hH : 0 < H) (hn : 1 ≤ n) (hs : (Fintype.card I:ℝ) ≤ n^4)
    (hM : Fintype.card I*H ≤ M) (hB : 2*H*n^3 ≤ M) (hr : 0 ≤ R) :
    |discrepancy p f (depth D h)| ≤ remainder H n M R ε δ :=
  variation D h p f B.steps hH hn hs hM hB hr B.fees B.mono
    B.lower.1 B.upper.1 B.lower.2 B.upper.2


end
end Erdos137.Calibration.Varying
#print axioms Erdos137.Calibration.Varying.Bounds.apply

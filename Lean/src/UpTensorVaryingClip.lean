import UpTensorVaryingBound
namespace Erdos137.Calibration.Varying
open Finset Real
open scoped Classical BigOperators
noncomputable section
variable {P : Type} {A : P → Type} [Fintype P] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, PartialOrder (A i)]
    (D : ℝ) (h : ∀ i, A i → ℝ) (p : ((∀ i, A i)) → ℝ)
    (f : (((∀ i, A i)) → ℝ) → ℝ) {H n M R ε δ T : ℝ}

theorem clip_ready (hh : ∀ i j, h i j ∈ Set.Icc 0 H) (hanti : ∀ i, Antitone (h i))
    (hp : ∀ j, |p j| ≤ M) (hf : Monotone f) (hH : 0 < H) (hn : 1 ≤ n)
    (h₀ : 2*H*n^3 ≤ D) (hT : D+Fintype.card P * H + 2*H*n^3 ≤ T)
    (hc : ∀ t ∈ Set.Icc 0 T, |discrepancy p f (fun _ => t)| ≤ δ)
    (hs : ∀ l u, (∀ j, 0 ≤ l j) → (∀ j, l j ≤ u j) → (∀ j, u j ≤ T) →
      Antitone u → sweep p f R ε l u) :
    Bounds D h p f H n M R ε δ := by
  have hpos : 0 ≤ 2*H*n^3 := by positivity
  have hm : 0 ≤ mean h :=
    sum_nonneg fun i _ => expect_nonneg fun j _ => (hh i j).1
  have hM : mean h ≤ Fintype.card P * H := by
    simpa [mean] using sum_le_sum (s:=univ) (fun i _ =>
      expect_le univ_nonempty fun j _ => (hh i j).2)
  have hlo : D + mean h - 2*H*n^3 ∈ Set.Icc 0 T := ⟨by linarith,by linarith⟩
  have hhi : D + mean h + 2*H*n^3 ∈ Set.Icc 0 T := ⟨by linarith,by linarith⟩
  have ha : Antitone (depth D h) := fun i j hle =>
    add_le_add le_rfl (sum_le_sum fun k _ => hanti k (hle k))
  have hd (j) : depth D h j ∈ Set.Icc 0 T := by
    have hs₀ := sum_nonneg (s:=univ) fun i _ => (hh i (j i)).1
    have hs₁ : (∑ i, h i (j i)) ≤ Fintype.card P * H := by
      simpa using sum_le_sum (s:=univ) (fun i _ => (hh i (j i)).2)
    unfold depth
    exact ⟨by linarith,by linarith⟩
  refine ⟨hh,hp,hf,⟨?_,(abs_le.mp (hc _ hlo)).2⟩,⟨?_,(abs_le.mp (hc _ hhi)).1⟩⟩
  · exact hs _ _ (fun _ => hlo.1) (fun _ => le_max_right ..)
      (fun j => max_le (hd j).2 hlo.2) (fun _ _ hij => max_le_max (ha hij) le_rfl)
  exact hs _ _ (fun j => le_min (hd j).1 hhi.1) (fun _ => min_le_right ..)
    (fun _ => hhi.2) antitone_const

end
end Erdos137.Calibration.Varying
#print axioms Erdos137.Calibration.Varying.clip_ready


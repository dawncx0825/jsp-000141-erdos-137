import PriceFactorKey

namespace Erdos137.Scalar.Frame
open Matrix Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price
open Erdos137.Shift OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Module Erdos137.Up Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) {u : E} {hu : u^2=3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))


theorem quote_vanish (l : ℕ) (σ : Gal(E/ℚ)) {v : ℝ} (hv : 1 ≤ v) {b : ℕ} (hb : Z < b) :
    (quoteFactor (hu:=hu) P l σ hv b)^2 = 1 := by
  unfold quoteFactor
  split
  next hx =>
    let i := ((galIndex hζ hF).symm σ).1
    let j := ((galIndex hζ hF).symm σ).2
    let s := (j,currentCell hv hx)
    let g := steps (hu:=hu) P l i s b
    obtain ⟨_,e,he⟩ := g.exact_row
    let _ : IsEmpty (Live (portOrder ((P i).middle.exitList l s (markPart (family hζ hm hf hF Y A hd) (r*q) i s))) b) := by
      constructor
      intro a
      let y := e a
      let R := (reset (Q i) t).T y.val
      have hZ : R.Z = Z := (reset (Q i) t).ht _
      have h₀ : R.orderAt s ≤ R.Z := by
        unfold Request.orderAt Flow.inlet
        rw [Sum.elim_inl]
        split
        · exact R.cap _
        exact (R.le _).trans (R.cap _)
      exact (not_le.mpr hb) (y.property.trans (h₀.trans_eq hZ))
    change g.factor^2 = 1
    rw [← he,det_isEmpty,one_pow]
  exact one_pow _

theorem quote_sum_extend (l : ℕ) (σ : Gal(E/ℚ)) {v : ℝ} (hv : 1 ≤ v)
    (w₀ : FinPlace E) {N : ℕ} (hN : Z ≤ N) :
    (∑ b ∈ range N, price (slotMap w₀ σ (quoteFactor (hu:=hu) P l σ hv (b+1)))) =
      ∑ b ∈ range Z, price (slotMap w₀ σ (quoteFactor (hu:=hu) P l σ hv (b+1))) := by
  symm
  refine sum_subset (range_mono hN) ?_
  intro b _ hb
  have hh := congrArg (fun z => price (slotMap w₀ σ z))
    (quote_vanish (hu:=hu) P l σ hv (b:=b+1) (by simp at hb;omega))
  rw [map_pow,price_pow,map_one,show price (1:ℂ_[w₀.resPrime]) = 0 by simp [price]] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh]
end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.quote_sum_extend
